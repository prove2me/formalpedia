-- Prove2me | Theorems.hex_78.hex_ae.Thm_GlobalTheory_ThKLevelCpt_exists_compact_of_entries
-- name    : GlobalTheory.ThKLevelCpt.exists_compact_of_entries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:44:41.175608+00:00
-- url     : https://prove2.me/theorems/78aeb807-8ab7-565b-9420-42a78c0e6b04
-- title:
--   Th KLevel Cpt: exists compact of entries
-- statement:
--   The Th KLevel Cpt construction uses the exists compact of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLevelCompact.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLevelCompact.lean#L18-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_f8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatLevel
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_41.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIsClosedStatement
import Definitions.hex_7d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePreservingAdelicMatrixBoundedStatement
import Definitions.hex_e4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLevelCompact
import Theorems.hex_3a.hex_10.Thm_GlobalTheory_Mem_ClassFinite_exists_compact_of_entries
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_StabCompact_exists_compact_of_entries
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThKLevelCpt

theorem GlobalTheory.ThKLevelCpt.exists_compact_of_entries : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (d : ℕ) (J : Matrix (Fin d) (Fin d) E) (K : Set (AE F E)), IsCompact K →
    ∃ C : Set (UA σ J), IsCompact C ∧ ∀ g : UA σ J, (∀ i j, mat g i j ∈ K) → (∀ i j, mat g⁻¹ i j ∈ K) → g ∈ C := by sorry
