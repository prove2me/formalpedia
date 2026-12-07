-- Prove2me | Theorems.hex_7b.hex_19.Thm_GlobalTheory_ThKLevelOpen_smul_mulVec_mem
-- name    : GlobalTheory.ThKLevelOpen.smul_mulVec_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:44:35.20651+00:00
-- url     : https://prove2.me/theorems/7b19e934-4b34-56e2-b9c8-bf2ed20fbdf9
-- title:
--   Th KLevel Open: smul mul Vec mem
-- statement:
--   The Th KLevel Open construction uses the smul mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLevelOpenNbhd.lean#L83-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLevelOpenNbhd.lean#L83-L129

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_f8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatLevel
import Definitions.hex_6f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeLevelOpenNbhd
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThKLevelOpen
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThKLevelOpen.smul_mulVec_mem {d : ℕ} (W : Spc F E d) (w : Pl F) {m : ℕ} (B : Module.Basis (Fin m) (AF F) (AE F E))
    (e : Fin m → E) (hB : ∀ j, B j = inclR (F := F) (AF F) (e j)) (N : ℤ) (hN0 : N ≠ 0)
    (hN : ∀ y ∈ W.L, ∀ i l j, (N : E) • Pi.single i (e j * y l) ∈ W.L)
    (M : Matrix (Fin d) (Fin d) (AE F E)) (hM : ∀ i l j, B.repr (M i l) j ∈ nbhd F N)
    (a : AF F) (ha : At (evFin F w) a) (hai : evFin F w a ∈ w.adicCompletionIntegers F)
    (y : Fin d → E) (hy : y ∈ W.L) :
    a • (M *ᵥ fun i => inclR (F := F) (AF F) (y i)) ∈ GlobalTheory.InertSph.latAt W w := by sorry
