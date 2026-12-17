-- Prove2me | Theorems.hex_b4.hex_6a.Thm_GlobalTheory_TwU_SeamKer_seam_kerTh
-- name    : GlobalTheory.TwU.SeamKer.seam_kerTh
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:10:00.071647+00:00
-- url     : https://prove2.me/theorems/b46a2d5c-7cd8-5e18-931c-ea3df1d0758d
-- title:
--   Seam Ker: seam ker Th
-- statement:
--   The Seam Ker construction uses the seam ker Th property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnFieldKernelPushforwardEqHostKernelFunction.lean#L38-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnFieldKernelPushforwardEqHostKernelFunction.lean#L38-L67

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Definitions.hex_9b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HostHomToColumnFieldHomMemPeriodLatticeIffStatement
import Definitions.hex_d5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HostHomToColumnFieldHomMemTwistedLatticeIffStatement
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeSetExponentTransportFieldIsomorphismStatement
import Definitions.hex_bc.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexCoordinatesColumnFieldIdentificationStatement
import Definitions.hex_00.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RepsOfEqImageStatement
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnFieldKernelPushforwardEqHostKernelFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.SeamKer
open Formalism.L2.Th1.H
variable {D : D7} {X : Fields}

theorem GlobalTheory.TwU.SeamKer.seam_kerTh : ∀ {D : D7} {X : Fields} (s : Seam D X), s.Ok → ∀ {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) {a b : ℕ} (SS : Finset (HeightOneSpectrum (𝓞 X.E))) (cl : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (Ξ : HomE X.E a b → ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → δ ≠ 0 → B.VecP χ → 0 < cl → (∀ Q ∈ (SS.map (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s.iE)).toEmbedding), conjPrime₂ Q ∉ (SS.map (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s.iE)).toEmbedding)) → TaylorLogMetric.admitted D a b (s.lat N) (s.lat N') → DatLoc D cc (SS.map (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s.iE)).toEmbedding) cl (s.lat N) (s.lat N') (fun x => Ξ (seamHom s x)) → s.push (thC (X.embC s.σ₀) δ D.host.d (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹ (ambOf s B χ cD).AA SS N N' cl Ξ ((ambOf s B χ cD).e a b N N')) = kerTh B χ (SS.map (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv s.iE)).toEmbedding) cl (s.lat N) (s.lat N') (fun x => Ξ (seamHom s x)) := by sorry
