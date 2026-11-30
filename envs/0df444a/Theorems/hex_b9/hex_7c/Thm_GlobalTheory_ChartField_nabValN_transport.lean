-- Prove2me | Theorems.hex_b9.hex_7c.Thm_GlobalTheory_ChartField_nabValN_transport
-- name    : GlobalTheory.ChartField.nabValN_transport
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:43:40.759436+00:00
-- url     : https://prove2.me/theorems/b97c1bda-1993-5328-9dcc-09f5d7fb10a0
-- title:
--   Chart Field: nab Val N transport
-- statement:
--   The Chart Field construction uses the nab Val N transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/NabValNTransport.lean#L19-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/NabValNTransport.lean#L19-L95

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_b2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValuesEqOfRelatedBiextensions
import Definitions.hex_a3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeries
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffDmonNCongr
import Definitions.hex_a7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NabValNTransport
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
open GlobalTheory.ChartCmp GlobalTheory.ChartVal GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.ChartField
open GlobalTheory.FBMap

theorem GlobalTheory.ChartField.nabValN_transport (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] [Module.Free ℤ O]
    [Module.Finite ℤ O] [IsReduced O] (k : Type) [Field k] [Algebra ℚ k] [Algebra R k] (B B' : FB R d O)
    (φ φi : Pt R 1 d) (h h' : PS k 2 d) (hh : B.IsCanonGauge k h) (hh' : B'.IsCanonGauge k h')
    (T : Type) [Fintype T] (r : T → ℕ) (cc : T → T) (isX : T → Prop) (σ : T → O →+* k) (h1 : ∀ τ, cc (cc τ) = τ)
    (h2 : ∀ τ, isX τ ∨ isX (cc τ)) (h3 : ∀ τ a, σ (cc τ) a = σ τ (star a))
    (h4 : ∀ τ τ', τ ≠ τ' → ∃ a, IsUnit (σ τ a - σ τ' a)) (u u' : (Σ τ : T, Fin (r τ)) → Fin d → k)
    (hu' : ∀ l a, (dAct k B' a).mulVec (u' l) = σ l.1 a • u' l)
    (hu : ∀ l, u l = ((dLin φ).map (algebraMap R k)).mulVec (u' l)) (n : ℕ) (P : MvPolynomial (Letter T r n) k)
    (hP : P ∈ harmK r n k cc isX (fun _ => 1)) (w0 : O) (q : ℕ) (f' : PS R n d) (m : ℕ) (hm : m = P.totalDegree + 2)
    (ε : PS R 2 d) (hε : JRel m B B' φ φi ε) :
    nabValN B k h w0 q (MvPowerSeries.map (algebraMap R k) (ev (n := n) (fun b => comp1 φi (pt R (n := n) d b))
        (f' * ∏ b : Fin n, (ev ![pt R (n := n) d b, comp1 (B'.A.act w0) (pt R (n := n) d b)] ε) ^ q)))
      (fun ℓ : Letter T r n => ℓ.2.2) (fun ℓ : Letter T r n => u ⟨ℓ.1, ℓ.2.1⟩) P =
    nabValN B' k h' w0 q (MvPowerSeries.map (algebraMap R k) f') (fun ℓ : Letter T r n => ℓ.2.2)
      (fun ℓ : Letter T r n => u' ⟨ℓ.1, ℓ.2.1⟩) P := by sorry
