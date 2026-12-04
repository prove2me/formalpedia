-- Prove2me | Theorems.hex_d9.hex_3b.Thm_BaseChangeColon_BC_bc_div
-- name    : BaseChangeColon.BC.bc_div
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:27:39.627102+00:00
-- url     : https://prove2.me/theorems/d93b7a1f-201d-4a18-9306-ed539c6bb422
-- title:
--   BC: bc div
-- statement:
--   The BC construction uses the bc div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IsModelOverRamifiedBaseChange.lean#L113-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IsModelOverRamifiedBaseChange.lean#L113-L142

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_43.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PIntNumBaseChange
import Definitions.hex_20.hex_79.Def_Development_WeilBound_CoreStatements_IdealCycleValues_FlatColon
import Definitions.hex_b1.hex_f0.Def_Development_WeilBound_CoreStatements_IdealCycleValues_OfIdealCycleNe
import Definitions.hex_3b.hex_61.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IsModelOverRamifiedBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.BC
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {O O' : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra O O'] {ϖ : O} {ϖ' : O'} {u : O'ˣ} {e : ℕ}

theorem BaseChangeColon.BC.bc_div (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') (he : 0 < e)
    (h : algebraMap O O' ϖ = u * ϖ' ^ e) {d : ℕ} (P : Ideal (MRing ι O)) (hP : IsModelOver P d)
    (hP' : IsModelOver (P.map (MvPolynomial.map (algebraMap O O'))) d) (a : K → ℕ) (f : MRing ι O)
    (hf : IsMultiHomog f a) (hfP : f ∉ P) (bs : Fin d → K → ℤ) :
    NN (P.map (MvPolynomial.map (algebraMap O O')) ⊔
      Ideal.span {MvPolynomial.map (algebraMap O O') f}) bs = e * NN (P ⊔ Ideal.span {f}) bs := by sorry
