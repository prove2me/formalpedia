-- Prove2me | Theorems.hex_b7.hex_fb.Thm_UpperTheory_V_Lit_JL_tw
-- name    : UpperTheory.V.Lit.JL.tw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:42:45.429579+00:00
-- url     : https://prove2.me/theorems/b7fbf0e0-ad8f-5f0f-bebb-e70932cd9884
-- title:
--   JL: tw
-- statement:
--   The JL construction uses the tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/JacquetLanglandsLattices/ExistsIntertwinerIff.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/JacquetLanglandsLattices/ExistsIntertwinerIff.lean#L20-L33

import Definitions.hex_98.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LocF
import Definitions.hex_05.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalTwists_Reduce
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_7f.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_JacquetLanglandsLattices_ExistsIntertwinerIff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.BasicNotions GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.JL

theorem UpperTheory.V.Lit.JL.tw :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (π : TR.CuspSub F 2) (s : ℂ), ∃ (π' : TR.CuspSub F 2) (T : π.V ≃ₗ[ℂ] π'.V), (∀ φ g, (T φ).1.1 g = φ.1.1 g * ((chiDet 2 (Model.absC F s) g : ℂˣ) : ℂ)) ∧ (∀ v m, π.HasInfChar v m → π'.HasInfChar v (m.map (· + s))) ∧ (∀ v i j φ, ∃ h : TR.Eop v i j φ.1 ∈ π.V, TR.Eop v i j (T φ).1 = (T ⟨_, h⟩).1 + (if i = j then s else 0) • (T φ).1) ∧ ∀ τ τ' : SmIrr (GL (Fin 2) (Af F)), IsTw s τ τ' → (π.IsFinComp τ ↔ π'.IsFinComp τ') := by sorry
