-- Prove2me | Theorems.hex_66.hex_77.Thm_P2M_GlobalTheory_EisRestrict_LatLocPre_crd___a4073ce13d05
-- name    : P2M_GlobalTheory_EisRestrict_LatLocPre_crd___a4073ce13d05
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:56:56.629517+00:00
-- url     : https://prove2.me/theorems/6677a4af-2a2d-5519-ac47-a545bbbead33
-- title:
--   P2 M Global Theory Eis Restrict Lat Loc Pre crd   a4073ce13d05: P2 M Global Theory Eis Restrict Lat Loc Pre crd   a4073ce13d05
-- statement:
--   The P2 M Global Theory Eis Restrict Lat Loc Pre crd   a4073ce13d05 construction uses the P2 M Global Theory Eis Restrict Lat Loc Pre crd   a4073ce13d05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLocalLatticeMembership.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLocalLatticeMembership.lean#L78-L80

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_98.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLocalLatticeMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrict GlobalTheory.EisRestrict.LatLocPre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (X Y : Matrix (Fin n) (Fin (r + 1)) E)
variable {σ J X Y}
variable (σ J X Y)
variable {σ J X Y}

theorem P2M_GlobalTheory_EisRestrict_LatLocPre_crd___a4073ce13d05 (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) (u : Fin (dim σ J X Y) → E) :
    crd σ J X Y h hJ hW (ι σ J X Y u) = u := by sorry

alias «GlobalTheory».«EisRestrict».«LatLocPre».«crd_ι» := P2M_GlobalTheory_EisRestrict_LatLocPre_crd___a4073ce13d05
