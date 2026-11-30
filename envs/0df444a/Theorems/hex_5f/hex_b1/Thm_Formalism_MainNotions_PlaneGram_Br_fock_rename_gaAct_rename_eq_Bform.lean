-- Prove2me | Theorems.hex_5f.hex_b1.Thm_Formalism_MainNotions_PlaneGram_Br_fock_rename_gaAct_rename_eq_Bform
-- name    : Formalism.MainNotions.PlaneGram.Br.fock_rename_gaAct_rename_eq_Bform
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:46:46.193142+00:00
-- url     : https://prove2.me/theorems/5fb156d5-c5af-5249-aeeb-106e83e7b6f2
-- title:
--   Br: fock rename ga Act rename eq Bform
-- statement:
--   The Br construction uses the fock rename ga Act rename eq Bform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L370-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L370-L373

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)

theorem Formalism.MainNotions.PlaneGram.Br.fock_rename_gaAct_rename_eq_Bform (F H : MvPolynomial (PlaneGramData.TL J Dt.nL r × Fin r) (G.KK O)) :
    fock (rename (Prod.map (gO Dt) id) F) ((toData Dt).gaAct (rename (Prod.map (gO Dt) id) H)) = Dt.Bform F H := by sorry
