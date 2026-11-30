-- Prove2me | Theorems.hex_cd.hex_dc.Thm_UpperTheory_V_U3_tanCoc_determines
-- name    : UpperTheory.V.U3.tanCoc_determines
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:27:20.520638+00:00
-- url     : https://prove2.me/theorems/cddcbf97-e8e5-59ad-827a-75c4fb26097a
-- title:
--   U3: tan Coc determines
-- statement:
--   The U3 construction uses the tan Coc determines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/TanDet.lean#L408-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/TanDet.lean#L408-L432

import Definitions.hex_95.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Rigid0
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_42.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_nakayama
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_6e.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_TanDet
import Theorems.hex_6a.hex_40.Thm_P2M_UpperTheory_V_abelian__nakayama_9eaafcd1b9e3
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV

theorem UpperTheory.V.U3.tanCoc_determines :
    ∀ {l : ℕ} [Fact l.Prime] {c : Coef l} {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      {η : Γ →* ℤˣ} {Ψ : Γ →* (c.O)ˣ} {N : Set Γ} {ι : H →* Γ} {hι : Continuous ι}
      {U : Univ (GCond.noCondition c.O (η.comp ι) (Ψ.comp ι))} {I : Ideal U.R} {cc g₁ : Γ} (S : SRing N hι U I cc g₁) (M : Model S (PadicAlgCl l)), l ≠ 2 → Marks η Ψ cc g₁ →
      ∀ F : S.R →ₐ[c.O] DualNumber (PadicAlgCl l), IsLocPt (dualFst F) →
        IsCoc (push (dualFst F) S.r.hom) (tanCoc F S.r.hom) ∧ NormCoc cc g₁ (push (dualFst F) S.r.hom) (tanCoc F S.r.hom) ∧
        (∀ g ∈ N, tanCoc F S.r.hom g = 0) ∧ Continuous (tanCoc F S.r.hom) ∧
        ∀ F' : S.R →ₐ[c.O] DualNumber (PadicAlgCl l), dualFst F' = dualFst F → ∀ a a' : PadicAlgCl l,
          a • tanCoc F S.r.hom + a' • tanCoc F' S.r.hom = 0 → ∀ y, a * (F y).snd + a' * (F' y).snd = 0 := by sorry
