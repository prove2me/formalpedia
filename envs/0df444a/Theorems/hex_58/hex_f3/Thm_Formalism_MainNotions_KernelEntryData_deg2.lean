-- Prove2me | Theorems.hex_58.hex_f3.Thm_Formalism_MainNotions_KernelEntryData_deg2
-- name    : Formalism.MainNotions.KernelEntryData.deg2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:01:42.634096+00:00
-- url     : https://prove2.me/theorems/58f3b2ce-80b9-516d-836b-6734e027d0e5
-- title:
--   Kernel Entry Data: deg2
-- statement:
--   The Kernel Entry Data construction uses the deg2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/KernelEntryData.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/KernelEntryData.lean#L68-L69

import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
import Definitions.hex_3c.hex_ab.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_KernelEntryData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {p : ℕ} {Kc : Type} [Field Kc] {Oc : Subring Kc}

theorem Formalism.MainNotions.KernelEntryData.deg2 (n : Fin 2 →₀ ℕ) : n.degree = n 0 + n 1 := by sorry
