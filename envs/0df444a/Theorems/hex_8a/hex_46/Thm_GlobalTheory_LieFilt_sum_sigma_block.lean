-- Prove2me | Theorems.hex_8a.hex_46.Thm_GlobalTheory_LieFilt_sum_sigma_block
-- name    : GlobalTheory.LieFilt.sum_sigma_block
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:17:52.930172+00:00
-- url     : https://prove2.me/theorems/8a46ee09-fda1-57cf-909d-88ebd140863a
-- title:
--   Lie Filt: sum sigma block
-- statement:
--   The Lie Filt construction uses the sum sigma block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalNonarchimedeanPoint.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalNonarchimedeanPoint.lean#L39-L43

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_36.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtIntegralPoint
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfIsGrpPullback
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalNonarchimedeanPoint
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
open GlobalTheory GlobalTheory.LieFilt
open ReciprocityTheory.ChartRestriction.G.PullbackSections
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.LieFilt.sum_sigma_block {ι : Type} [Fintype ι] {r : ι → ℕ} {M : Type} [AddCommMonoid M]
    (f : (Σ τ, Fin (r τ)) → M) (τ : ι) (hf : ∀ s : Σ τ, Fin (r τ), s.1 ≠ τ → f s = 0) :
    ∑ s, f s = ∑ j, f ⟨τ, j⟩ := by sorry
