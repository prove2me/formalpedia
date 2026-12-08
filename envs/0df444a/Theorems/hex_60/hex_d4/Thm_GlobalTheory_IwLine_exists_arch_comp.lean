-- Prove2me | Theorems.hex_60.hex_d4.Thm_GlobalTheory_IwLine_exists_arch_comp
-- name    : GlobalTheory.IwLine.exists_arch_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:59:30.444477+00:00
-- url     : https://prove2.me/theorems/60d42acc-221a-5ddb-b5d6-491c81607df5
-- title:
--   Iw Line: exists arch comp
-- statement:
--   The Iw Line construction uses the exists arch comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfSig.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfSig.lean#L26-L40

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairLatticeLocalSplitStatement
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorLatticeLocalStatement
import Definitions.hex_47.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIwasawaMajorantFrameStatement
import Definitions.hex_89.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicArchimedeanEigenvectorStatement
import Definitions.hex_c6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLineStatement
import Definitions.hex_17.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantFrameCommutesCartanStatement
import Definitions.hex_d8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhereStatement
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwLine
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
open Classical

theorem GlobalTheory.IwLine.exists_arch_comp (x : ∀ w : InfinitePlace F, GArch σ J w) :
    ∃ q : GAd σ J, (∀ v, proj σ J v q = 1) ∧ ∀ w, projArch σ J w q = x w := by sorry
