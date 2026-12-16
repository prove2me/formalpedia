-- Prove2me | Theorems.hex_ce.hex_e7.Thm_GlobalTheory_ReBase_prM_mul
-- name    : GlobalTheory.ReBase.prM_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:45:11.76961+00:00
-- url     : https://prove2.me/theorems/cee754db-5c45-58a0-bac8-bca1847ad00b
-- title:
--   Re Base: pr M mul
-- statement:
--   The Re Base construction uses the pr M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseArch.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ReBaseArch.lean#L61-L64

import Mathlib
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_89.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProductMap
import Definitions.hex_2a.hex_e5.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseArch
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ReBase
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ReBase.prM_mul {κ : Type} [Fintype κ] [DecidableEq κ] (e : R) (he : e * e = e) {M : Matrix ι ι A} {N : Matrix κ κ A}
    {D : Matrix ι κ A} (h : M * D = D * N) : prM e he ι M * D = D * prM e he κ N := by sorry
