-- Prove2me | Theorems.hex_cb.hex_96.Thm_P2M_Formalism_MainNotions_BridgeLemma_tie_Dl_eq__d13a5a252e5e
-- name    : P2M_Formalism_MainNotions_BridgeLemma_tie_Dl_eq__d13a5a252e5e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:58:08.722076+00:00
-- url     : https://prove2.me/theorems/cb96b72d-4f7e-5c29-9a4e-53c861d0c260
-- title:
--   P2 M Formalism Main Notions Bridge Lemma tie Dl eq  d13a5a252e5e: P2 M Formalism Main Notions Bridge Lemma tie Dl eq  d13a5a252e5e
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma tie Dl eq  d13a5a252e5e construction uses the P2 M Formalism Main Notions Bridge Lemma tie Dl eq  d13a5a252e5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SplittingAdmissibleOfTermData.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SplittingAdmissibleOfTermData.lean#L64-L68

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_0b.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplittingAdmissibleOfTermData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma_tie_Dl_eq__d13a5a252e5e {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
    (F : FlagG S r T) (F' : FlagG S r T') (j : ℕ) (hj : j ≤ r + 1) :
    Dl F F' j = ((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj)).det := by sorry

alias «Formalism».«MainNotions».«BridgeLemma».«tie_Dl_eq'» := P2M_Formalism_MainNotions_BridgeLemma_tie_Dl_eq__d13a5a252e5e
