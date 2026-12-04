-- Prove2me | Theorems.hex_d1.hex_a3.Thm_GlobalTheory_Pst_QuotLine_exists_dmap_ne_zero
-- name    : GlobalTheory.Pst.QuotLine.exists_dmap_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:03:35.532222+00:00
-- url     : https://prove2.me/theorems/d1a326c3-82e9-5484-b01d-b86d82d225a2
-- title:
--   Quot Line: exists dmap ne zero
-- statement:
--   The Quot Line construction uses the exists dmap ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGaloisRepInducedMatches.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGaloisRepInducedMatches.lean#L28-L28

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlargeStatement
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficieStatement
import Definitions.hex_77.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankDpstUnramifiedLeDimRepresentationStatement
import Definitions.hex_d5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimensionStatement
import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Theorems.hex_9c.hex_64.Thm_GlobalTheory_Pst_DmapNonzero_exists_dmap_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne
open TensorProduct Module
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.QuotLine

theorem GlobalTheory.Pst.QuotLine.exists_dmap_ne_zero : ∀ {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K : FinExt l} {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [FiniteDimensional ℚ_[l] LL], (∀ (W : Type) [AddCommGroup W] [Module LL W] [Module ℚ_[l] W] [IsScalarTower ℚ_[l] LL W] [FiniteDimensional ℚ_[l] W] (ρW : Representation LL ↥(GK K) W), Module.rank ↥(MaximalUnramifiedExtension l) (DpstUr P ρW) ≤ finrank ℚ_[l] W) → ∀ {V V' : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V] [FiniteDimensional LL V] [AddCommGroup V'] [Module LL V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] LL V'] {ρ : Representation LL ↥(GK K) V} {ρ' : Representation LL ↥(GK K) V'} {f : V →ₗ[LL] V'} (hf : ∀ g v, f (ρ g v) = ρ' g (f v)), IsPst P ρ → f ≠ 0 → ∃ x : ↥(Dpst P ρ), GlobalTheory.Pst.DpstMap.dmap P hf x ≠ 0 := by sorry
