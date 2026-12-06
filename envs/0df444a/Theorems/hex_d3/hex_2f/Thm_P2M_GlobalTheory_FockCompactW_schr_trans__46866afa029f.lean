-- Prove2me | Theorems.hex_d3.hex_2f.Thm_P2M_GlobalTheory_FockCompactW_schr_trans__46866afa029f
-- name    : P2M_GlobalTheory_FockCompactW_schr_trans__46866afa029f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:51:36.423745+00:00
-- url     : https://prove2.me/theorems/d32f9adf-5a05-5050-a3c9-e2fd2392782f
-- title:
--   P2 M Global Theory Fock Compact W schr trans  46866afa029f: P2 M Global Theory Fock Compact W schr trans  46866afa029f
-- statement:
--   The P2 M Global Theory Fock Compact W schr trans  46866afa029f construction uses the P2 M Global Theory Fock Compact W schr trans  46866afa029f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactUnitaryPreservesPolynomialFock.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactUnitaryPreservesPolynomialFock.lean#L75-L78

import Mathlib
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMemOfMem
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergCommutingOperatorBlindToArchimedeanFibStatement
import Definitions.hex_17.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSchwartzArchimedeanSliceAdelicSchwartz
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteWeightComplementaryArchimedeanSchwar
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.FockCompactW
open GlobalTheory.RealLift
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_FockCompactW_schr_trans__46866afa029f (ψ : AddChar (AF F) ℂ) {κ : Type} [Fintype κ] (w : κ → AF F) (Φ : (κ → AF F) → ℂ) :
    GlobalTheory.WeilM.schr ψ (w, 0) Φ = fun y => Φ (y + w) := by sorry

alias «GlobalTheory».«FockCompactW».«schr_trans'» := P2M_GlobalTheory_FockCompactW_schr_trans__46866afa029f
