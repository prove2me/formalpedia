-- Prove2me | Theorems.hex_65.hex_e6.Thm_GlobalTheory_SUTrunc_idem_mul_self
-- name    : GlobalTheory.SUTrunc.idem_mul_self
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:43:43.78982+00:00
-- url     : https://prove2.me/theorems/65e6b601-5186-5b1b-8e92-08f55ec09f10
-- title:
--   SUTrunc: idem mul self
-- statement:
--   The SUTrunc construction uses the idem mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSpecialUnitarySupportedAtPlaces.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSpecialUnitarySupportedAtPlaces.lean#L56-L67

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_e9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSpecialUnitarySupportedAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open Filter Topology
open GlobalTheory GlobalTheory.SUTrunc
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SUTrunc.idem_mul_self {S₁ : Finset (InfinitePlace F)} {S₂ : Finset (HeightOneSpectrum (𝓞 F))} {η : AF F}
    (h : IsPlacesIdem S₁ S₂ η) : η * η = η := by sorry
