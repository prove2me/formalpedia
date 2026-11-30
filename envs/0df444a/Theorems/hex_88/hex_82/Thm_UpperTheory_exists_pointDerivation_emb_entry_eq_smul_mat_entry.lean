-- Prove2me | Theorems.hex_88.hex_82.Thm_UpperTheory_exists_pointDerivation_emb_entry_eq_smul_mat_entry
-- name    : UpperTheory.exists_pointDerivation_emb_entry_eq_smul_mat_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:23.112457+00:00
-- url     : https://prove2.me/theorems/8882394a-30bb-5092-8b81-14daeb016ea8
-- title:
--   Upper Theory: exists point Derivation emb entry eq smul mat entry
-- statement:
--   The Upper Theory construction uses the exists point Derivation emb entry eq smul mat entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsPointDerivationEmbEntryEqSmulMatEntry.lean#L75-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/ExistsPointDerivationEmbEntryEqSmulMatEntry.lean#L75-L128

import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase
import Definitions.hex_de.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ExistsPointDerivationEmbEntryEqSmulMatEntry
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.U3.Mop

theorem UpperTheory.exists_pointDerivation_emb_entry_eq_smul_mat_entry :
    ∀ {O : Type} [CommRing O] (s : ℤˣ) (t : Oˣ) (a b : Fin 3 ⊕ Fin 3), ∃ (u : O) (a' b' : Fin 3), wt a' b' = wt6 a - wt6 b ∧
          ∀ {R Q : Type} [CommRing R] [Algebra O R] [AddCommGroup Q] [Module O Q] (x : R →ₐ[O] O), ∀ D ∈ PtDer x Q, ∀ y : GG 3 R,
            GG.map (x : R →+* O) y = ⟨tor O t, s⟩ → D (emb y a b) = u • D (y.mat a' b') := by sorry
