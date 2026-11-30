-- Prove2me | Theorems.hex_9e.hex_7a.Thm_ReciprocityTheory_PGsh_htLin
-- name    : ReciprocityTheory.PGsh.htLin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T11:09:43.658032+00:00
-- url     : https://prove2.me/theorems/9e7aabec-ad4e-4985-9f69-6dcc3608144a
-- title:
--   PGsh: ht Lin
-- statement:
--   The PGsh construction uses the ht Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/CharR.lean#L75-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/CharR.lean#L75-L90

import Definitions.hex_03.hex_d4.Def_ReciprocityTheory_DualLattices_ExistsLimTensor
import Definitions.hex_75.hex_83.Def_ReciprocityTheory_DualLattices_CharR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]

theorem ReciprocityTheory.PGsh.htLin (B : BX R₀) (hB1 : PairingPropertiesStatement B) {p : ℕ} (Tw : ATower R₀ p) (Dp : ∀ n, DualPair (Tw.R n)) :
    HtLinStatement B Tw Dp := by sorry
