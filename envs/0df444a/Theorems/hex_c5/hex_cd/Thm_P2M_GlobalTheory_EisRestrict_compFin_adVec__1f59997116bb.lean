-- Prove2me | Theorems.hex_c5.hex_cd.Thm_P2M_GlobalTheory_EisRestrict_compFin_adVec__1f59997116bb
-- name    : P2M_GlobalTheory_EisRestrict_compFin_adVec__1f59997116bb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:06:10.980143+00:00
-- url     : https://prove2.me/theorems/c5cd81aa-e295-554f-b3c0-de5abcbb9939
-- title:
--   P2 M Global Theory Eis Restrict comp Fin ad Vec  1f59997116bb: P2 M Global Theory Eis Restrict comp Fin ad Vec  1f59997116bb
-- statement:
--   The P2 M Global Theory Eis Restrict comp Fin ad Vec  1f59997116bb construction uses the P2 M Global Theory Eis Restrict comp Fin ad Vec  1f59997116bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLatticeAdaptedBasis.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLatticeAdaptedBasis.lean#L38-L41

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_c0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameOrthogonalDimensionStatement
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedHermitianNondegenerateStatement
import Definitions.hex_68.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedWittFrameStatement
import Definitions.hex_15.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLocalLatticeMembershipStatement
import Definitions.hex_ca.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeIsLatticeStatement
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSelfDualStatement
import Definitions.hex_f7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSplitStatement
import Definitions.hex_08.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedArchimedeanGlExistsStatement
import Definitions.hex_b8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanGlAdelicApproximationStatement
import Definitions.hex_59.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSumNormSumEqualStatement
import Definitions.hex_c1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLatticeAdaptedBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.EisRestrict
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_EisRestrict_compFin_adVec__1f59997116bb (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {k : ℕ} (z : Fin k → E) (i : Fin k) :
    compFin F E v (GlobalTheory.EisMidHt.adVec F z i) = inclR (F := F) (Fv F v) (z i) := by sorry

alias «GlobalTheory».«EisRestrict».«compFin_adVec'» := P2M_GlobalTheory_EisRestrict_compFin_adVec__1f59997116bb
