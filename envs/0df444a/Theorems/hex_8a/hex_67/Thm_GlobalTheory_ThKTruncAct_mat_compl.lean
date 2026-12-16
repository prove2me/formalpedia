-- Prove2me | Theorems.hex_8a.hex_67.Thm_GlobalTheory_ThKTruncAct_mat_compl
-- name    : GlobalTheory.ThKTruncAct.mat_compl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:07:58.980855+00:00
-- url     : https://prove2.me/theorems/8a6731a9-2697-5347-b1d4-78534bb67a57
-- title:
--   Th KTrunc Act: mat compl
-- statement:
--   The Th KTrunc Act construction uses the mat compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataPlacesUnramified.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataPlacesUnramified.lean#L31-L34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_f8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatLevel
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicElementPlaceFactorization
import Definitions.hex_74.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenPlacesStableStatement
import Definitions.hex_e5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataPlacesUnramified
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThKTruncAct
open GlobalTheory.TruncFix
open scoped Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKTruncAct.mat_compl {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (S : Finset (Pl F)) (l : UA σ J) :
    mat ((truncU S l)⁻¹ * l) - 1 = (1 - idem S) • (mat l - 1) := by sorry
