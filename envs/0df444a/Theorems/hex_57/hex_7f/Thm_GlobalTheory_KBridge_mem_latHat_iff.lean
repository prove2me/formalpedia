-- Prove2me | Theorems.hex_57.hex_7f.Thm_GlobalTheory_KBridge_mem_latHat_iff
-- name    : GlobalTheory.KBridge.mem_latHat_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:43:15.710233+00:00
-- url     : https://prove2.me/theorems/577f20dc-4e4c-537b-96ca-19edb92b8790
-- title:
--   KBridge: mem lat Hat iff
-- statement:
--   The KBridge construction uses the mem lat Hat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MajorantStabilizerIwasawaLine.lean#L52-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MajorantStabilizerIwasawaLine.lean#L52-L100

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Theorems.hex_a0.hex_b9.Thm_GlobalTheory_AdelicU_mem_latHat_iff
import Theorems.hex_24.hex_e7.Thm_GlobalTheory_LatticeLocalGlobal_mem_latHat_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KBridge
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.KBridge.mem_latHat_iff {n : ℕ} (X : Spc F E n) (z : Fin n → AE F E) :
    z ∈ latHat X ↔ (∀ i, infT F E (z i) = 0) ∧
      (fun i => finT F E (z i)) ∈ Formalism.MainNotions.StandardLattice.latHat F E (X.L : Set (Fin n → E)) := by sorry
