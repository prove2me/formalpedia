-- Prove2me | Theorems.hex_d0.hex_0c.Thm_GlobalTheory_ThKLevelOpen_mulVec_mem_latAt
-- name    : GlobalTheory.ThKLevelOpen.mulVec_mem_latAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:48:07.099041+00:00
-- url     : https://prove2.me/theorems/d00cdc80-0b60-5dd4-b59f-ebec44cde1d0
-- title:
--   Th KLevel Open: mul Vec mem lat At
-- statement:
--   The Th KLevel Open construction uses the mul Vec mem lat At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLevelOpenNbhd.lean#L131-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeLevelOpenNbhd.lean#L131-L147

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

theorem GlobalTheory.ThKLevelOpen.mulVec_mem_latAt {d : ℕ} (W : Spc F E d) (w : Pl F) {m : ℕ} (B : Module.Basis (Fin m) (AF F) (AE F E))
    (e : Fin m → E) (hB : ∀ j, B j = inclR (F := F) (AF F) (e j)) (N : ℤ) (hN0 : N ≠ 0)
    (hN : ∀ y ∈ W.L, ∀ i l j, (N : E) • Pi.single i (e j * y l) ∈ W.L)
    (P : Matrix (Fin d) (Fin d) (AE F E)) (hP : ∀ i l j, B.repr ((P - 1) i l) j ∈ nbhd F N)
    {z : Fin d → AE F E} (hz : z ∈ GlobalTheory.InertSph.latAt W w) : P *ᵥ z ∈ GlobalTheory.InertSph.latAt W w := by sorry
