-- Prove2me | Theorems.hex_5d.hex_25.Thm_Formalism_MainNotions_BridgeRowsGenus_split_conj_ne
-- name    : Formalism.MainNotions.BridgeRowsGenus.split_conj_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:52.259996+00:00
-- url     : https://prove2.me/theorems/5d25540a-3869-5412-8579-4b519d0ef19f
-- title:
--   Bridge Rows Genus: split conj ne
-- statement:
--   The Bridge Rows Genus construction uses the split conj ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RowsOneGenusOfLocalDiscriminant.lean#L26-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RowsOneGenusOfLocalDiscriminant.lean#L26-L49

import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.MainNotions.BridgeRowsGenus.split_conj_ne (hc : Formalism.BasicNotions.CMData F E) (T : ℕ) (hT : T.Prime) (hsp : Formalism.MainNotions.S.SplitsCompl E T)
    (p : Ideal (𝓞 E)) (hp : p.IsMaximal) (hTp : ((T : ℕ) : 𝓞 E) ∈ p) : conjIdeal (K := E) p ≠ p := by sorry
