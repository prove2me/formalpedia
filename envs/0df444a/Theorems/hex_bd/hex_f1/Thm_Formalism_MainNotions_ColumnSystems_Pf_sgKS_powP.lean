-- Prove2me | Theorems.hex_bd.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_sgKS_powP
-- name    : Formalism.MainNotions.ColumnSystems.Pf.sgKS_powP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T04:50:29.570249+00:00
-- url     : https://prove2.me/theorems/bdf1a81b-0268-5046-8b1d-88cf8a4baf63
-- title:
--   Pf: sg KS pow P
-- statement:
--   The Pf construction uses the sg KS pow P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SgKSPowP.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/SgKSPowP.lean#L23-L28

import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Definitions.hex_00.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopKeyFormSelfSoft
import Definitions.hex_70.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SgKSPowP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.sgKS_powP {X : Loc} {O : Type} [CommRing O] [IsDomain O] (C0 CE1 CE2 : ℝ) (j : Fin (numSeg X.TT))
    (i : Fin (segS X.TT j)) :
    sgKS O X j i ^ ((X.seg C0 CE1 CE2 j).P X.p i) = MvPolynomial.X ((topStart X j, true), 0) ^ (X.p ^ segG X.TT j) *
      MvPolynomial.X ((topOdd X j i, false), 0) ^ ((X.seg C0 CE1 CE2 j).P X.p i) := by sorry
