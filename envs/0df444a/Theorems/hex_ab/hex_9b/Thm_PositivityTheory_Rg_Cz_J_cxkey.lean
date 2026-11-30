-- Prove2me | Theorems.hex_ab.hex_9b.Thm_PositivityTheory_Rg_Cz_J_cxkey
-- name    : PositivityTheory.Rg.Cz.J.cxkey
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:37:06.588488+00:00
-- url     : https://prove2.me/theorems/ab9ba27c-34f8-5278-af08-86f672f87e6d
-- title:
--   J: cxkey
-- statement:
--   The J construction uses the cxkey property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/CoordConjAtEmb.lean#L26-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/CoordConjAtEmb.lean#L26-L49

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_e2.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_TensorFormCoordinates_CoordConjAtEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {E : Type} [Field E]

theorem PositivityTheory.Rg.Cz.J.cxkey [IsTotallyComplex E] (τ τ' : E →+* ℂ) :
    (1 / 2 : ℂ) * (coord τ' (atEmb τ 1) - Complex.I * coord τ' (atEmb τ Complex.I)) =
      if τ' = τ then 1 else 0 := by sorry
