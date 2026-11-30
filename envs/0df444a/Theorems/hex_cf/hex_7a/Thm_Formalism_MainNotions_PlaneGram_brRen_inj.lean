-- Prove2me | Theorems.hex_cf.hex_7a.Thm_Formalism_MainNotions_PlaneGram_brRen_inj
-- name    : Formalism.MainNotions.PlaneGram.brRen_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:58:10.274517+00:00
-- url     : https://prove2.me/theorems/cf7a8dbf-1ca3-50b7-809a-0deb4e39a738
-- title:
--   Plane Gram: br Ren inj
-- statement:
--   The Plane Gram construction uses the br Ren inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrRenExpandMonomial.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrRenExpandMonomial.lean#L22-L22

import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Definitions.hex_41.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrRenExpandMonomial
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
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable {K : Type} [Field K] {r : ℕ}

theorem Formalism.MainNotions.PlaneGram.brRen_inj : Function.Injective (fun a : Fin r => ((), a)) := by sorry
