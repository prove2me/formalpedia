-- Prove2me | Theorems.hex_a9.hex_b4.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_Ehat_eq__331ee98288a6
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_Ehat_eq__331ee98288a6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:08.286663+00:00
-- url     : https://prove2.me/theorems/a9b44bfc-2e78-5186-b673-59936f2d893e
-- title:
--   P2 M Formalism Main Notions Column Systems Pf Ehat eq  331ee98288a6: P2 M Formalism Main Notions Column Systems Pf Ehat eq  331ee98288a6
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf Ehat eq  331ee98288a6 construction uses the P2 M Formalism Main Notions Column Systems Pf Ehat eq  331ee98288a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/ChainEmbInj.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/ChainEmbInj.lean#L100-L104

import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LettersAtUpdate
import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero (KK O)] {N r : ℕ} [NeZero r]

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_Ehat_eq__331ee98288a6 {D : BlockData N} (hT : TieOK D) (i : Fin D.T.t) :
    D.Ehat O (r := r) i = X (scalZ N r D.T.t (Fin.castSucc i)) * X (scalS N r D.T.t (Fin.castSucc i)) +
      rename (chainEmb N r D.T.t) (pairP O r hT i) := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«Ehat_eq'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_Ehat_eq__331ee98288a6
