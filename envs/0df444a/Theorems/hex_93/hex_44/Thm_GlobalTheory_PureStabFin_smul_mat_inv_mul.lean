-- Prove2me | Theorems.hex_93.hex_44.Thm_GlobalTheory_PureStabFin_smul_mat_inv_mul
-- name    : GlobalTheory.PureStabFin.smul_mat_inv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:46:36.157454+00:00
-- url     : https://prove2.me/theorems/9344b7fa-1e5e-5075-9644-89c1cc06791a
-- title:
--   Pure Stab Fin: smul mat inv mul
-- statement:
--   The Pure Stab Fin construction uses the smul mat inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTrivialAtFiniteSet.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTrivialAtFiniteSet.lean#L14-L22

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition
import Definitions.hex_fc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryActionSchwartzInfStatement
import Definitions.hex_2d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTrivialAtFiniteSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.PureStabFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.PureStabFin.smul_mat_inv_mul {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (c : AF F) (g₁ g : UA σ J)
    (hg : c • (mat g - 1) = 0) (hg₁ : c • (mat g₁ - 1) = 0) : c • (mat (g₁⁻¹ * g) - 1) = 0 := by sorry
