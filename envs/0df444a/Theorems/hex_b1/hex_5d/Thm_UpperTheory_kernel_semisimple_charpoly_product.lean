-- Prove2me | Theorems.hex_b1.hex_5d.Thm_UpperTheory_kernel_semisimple_charpoly_product
-- name    : UpperTheory.kernel_semisimple_charpoly_product
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:49:37.089248+00:00
-- url     : https://prove2.me/theorems/b15d81a4-6c35-515f-8d35-225a87f3827c
-- title:
--   Upper Theory: kernel semisimple charpoly product
-- statement:
--   The Upper Theory construction uses the kernel semisimple charpoly product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/KernelSemisimpleCharpolyProduct.lean#L51-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/KernelSemisimpleCharpolyProduct.lean#L51-L62

import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_d4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigencharacterOfSummandCharZero
import Definitions.hex_13.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_KernelSemisimpleCharpolyProduct
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N

theorem UpperTheory.kernel_semisimple_charpoly_product :
    ∀ (Γ k : Type) [Group Γ] [Field k] (n c : ℕ) (a : Fin c → ℕ) (ρ : Γ →* GL (Fin n) k) (r : ∀ i, Γ →* GL (Fin (a i)) k), IsSSRep ρ → (∀ i, IsSSRep (r i)) → (∀ g, (ρ g : Matrix (Fin n) (Fin n) k).charpoly = ∏ i, (r i g : Matrix (Fin (a i)) (Fin (a i)) k).charpoly) → ∀ s, ρ s = 1 → ∀ i, r i s = 1 := by sorry
