-- Prove2me | Theorems.hex_84.hex_3c.Thm_GlobalTheory_ResidueEisenstein_finCovol_leviOne_last
-- name    : GlobalTheory.ResidueEisenstein.finCovol_leviOne_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T14:49:34.290453+00:00
-- url     : https://prove2.me/theorems/843c0d35-5c84-54b0-b067-7a7e465b21e7
-- title:
--   Residue Eisenstein: fin Covol levi One last
-- statement:
--   The Residue Eisenstein construction uses the fin Covol levi One last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCovolumeNormOneLeviWittFrameStabilizer.lean#L17-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCovolumeNormOneLeviWittFrameStabilizer.lean#L17-L53

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_d4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumnsStatement
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNeTopOfContinuousMulEquivSubgroup
import Definitions.hex_06.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicFrameDecompositionOfWittFrameStatement
import Definitions.hex_e0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneAdelicGLLocallyCompactDiscreteFiniteCovolStatement
import Definitions.hex_2e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicLeviNormOneLastColumnProdEquivStatement
import Definitions.hex_c6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundamentalDomainProdLtTopStatement
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeNormOneLeviWittFrameStabilizer
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)
open GlobalTheory GlobalTheory.ResidueEisenstein

theorem GlobalTheory.ResidueEisenstein.finCovol_leviOne_last : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E), IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → ∀ (π : Measure (GlobalTheory.StdPar.leviOne σ J X Y {Fin.last r})) (DM : Set (GlobalTheory.StdPar.leviOne σ J X Y {Fin.last r})), π.IsHaarMeasure → IsFundamentalDomain ((ratPts σ J).subgroupOf (GlobalTheory.StdPar.leviOne σ J X Y {Fin.last r})) DM π → π DM ≠ ⊤ := by sorry
