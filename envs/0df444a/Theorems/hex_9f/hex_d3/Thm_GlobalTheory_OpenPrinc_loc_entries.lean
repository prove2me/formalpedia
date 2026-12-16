-- Prove2me | Theorems.hex_9f.hex_d3.Thm_GlobalTheory_OpenPrinc_loc_entries
-- name    : GlobalTheory.OpenPrinc.loc_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:33:32.388485+00:00
-- url     : https://prove2.me/theorems/9fd392df-8d1c-56dc-9329-ad292180a7c2
-- title:
--   Open Princ: loc entries
-- statement:
--   The Open Princ construction uses the loc entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OpenCongruenceSubgroupPreservesPrincipalLattice.lean#L135-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OpenCongruenceSubgroupPreservesPrincipalLattice.lean#L135-L163

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrime
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_44.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIntegralAlt
import Definitions.hex_7a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenCongruenceSubgroupPreservesPrincipalLattice
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.OpenPrinc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.OpenPrinc.loc_entries {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (Λ : Submodule (𝓞 E) (Fin n → E))
    (hf : Module.Finite (𝓞 E) Λ) (hs : Submodule.span E (Λ : Set (Fin n → E)) = ⊤) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ (M : ℕ) (x : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)),
      (∀ y ∈ Formalism.L2.Herm.locL v Λ, ∃ z ∈ Formalism.L2.Herm.locL v Λ,
        x *ᵥ y - y = ((d * M : ℕ) : E ⊗[F] v.adicCompletion F) • z) →
      ∃ A : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F), (∀ i j, A i j ∈ intV E v) ∧
        x = 1 + (M : E ⊗[F] v.adicCompletion F) • A := by sorry
