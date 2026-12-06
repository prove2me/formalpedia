-- Prove2me | Theorems.hex_c2.hex_46.Thm_GlobalTheory_FockCompactW_sd_intertwine
-- name    : GlobalTheory.FockCompactW.sd_intertwine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:52:04.157901+00:00
-- url     : https://prove2.me/theorems/c24675ba-d96b-59c5-a038-d07b37b19c86
-- title:
--   Fock Compact W: sd intertwine
-- statement:
--   The Fock Compact W construction uses the sd intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactUnitaryPreservesPolynomialFock.lean#L203-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactUnitaryPreservesPolynomialFock.lean#L203-L218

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {Y : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.FockCompactW.sd_intertwine {M : Model σ Y W} {ψ : AddChar (AF F) ℂ} {χ₁ χ₂ : Chr F E} {om : Rep σ Y W}
    (hw : M.IsWeil ψ χ₁ χ₂ om) (h : UA σ W.J) {f f₁ g g₁ : SInf F (Fin n × Fin d)}
    (hf : Acts (evI F) (om (1, h)) f g) (hf₁ : Acts (evI F) (om (1, h)) f₁ g₁) {u : Matrix (Fin n) (Fin d) (AE F E)}
    (hD : SD (M.heisLine ψ u) f f₁) : SD (M.heisLine ψ (u * (mat h)ᵀ)) g g₁ := by sorry
