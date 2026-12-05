-- Prove2me | Theorems.hex_b2.hex_33.Thm_P2M_GlobalTheory_Mem_PsiTie_piChar_apply__1974814b1fe3
-- name    : P2M_GlobalTheory_Mem_PsiTie_piChar_apply__1974814b1fe3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:49:59.222478+00:00
-- url     : https://prove2.me/theorems/b233ea37-a363-5324-868f-2c30a2c6e4ee
-- title:
--   P2 M Global Theory Mem Psi Tie pi Char apply  1974814b1fe3: P2 M Global Theory Mem Psi Tie pi Char apply  1974814b1fe3
-- statement:
--   The P2 M Global Theory Mem Psi Tie pi Char apply  1974814b1fe3 construction uses the P2 M Global Theory Mem Psi Tie pi Char apply  1974814b1fe3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PsiLevelPairCompatibleOfColumnLevels.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PsiLevelPairCompatibleOfColumnLevels.lean#L40-L43

import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_08.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiLevelPairCompatibleOfColumnLevels
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PsiTie

theorem P2M_GlobalTheory_Mem_PsiTie_piChar_apply__1974814b1fe3 {K : Type} [Field K] {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] (H : ∀ i, Subgroup (G i))
    (lam : ∀ i, ↥(H i) →* Kˣ) (x : ↥(Subgroup.pi Set.univ H)) :
    Formalism.L2.Col.piChar H lam x = ∏ i, lam i (Formalism.L2.Col.piProj H i x) := by sorry

alias «GlobalTheory».«Mem».«PsiTie».«piChar_apply'» := P2M_GlobalTheory_Mem_PsiTie_piChar_apply__1974814b1fe3
