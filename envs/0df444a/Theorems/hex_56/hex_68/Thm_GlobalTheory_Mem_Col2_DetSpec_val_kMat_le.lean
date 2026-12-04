-- Prove2me | Theorems.hex_56.hex_68.Thm_GlobalTheory_Mem_Col2_DetSpec_val_kMat_le
-- name    : GlobalTheory.Mem.Col2.DetSpec.val_kMat_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:45:33.326486+00:00
-- url     : https://prove2.me/theorems/566818c3-6b37-55bf-b041-6cd50a8dbc38
-- title:
--   Det Spec: val k Mat le
-- statement:
--   The Det Spec construction uses the val k Mat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValDetSubOneLt.lean#L100-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValDetSubOneLt.lean#L100-L107

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.CharValCompare (IsFr dt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DetSpec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E]

theorem GlobalTheory.Mem.Col2.DetSpec.val_kMat_le {P : HeightOneSpectrum (𝓞 E)} {g : GL (Fin n) (AfE F E)} {f : Sp E n ≃ₗ[E] Sp E n}
    {N : Submodule (𝓞 E) (Sp E n)} (hg : Formalism.L2.Herm.Carries g (stdLat E n) N) (hf : IsFr P N f) (i j : Fin n) :
    Valued.v (kMat P g f i j) ≤ 1 := by sorry
