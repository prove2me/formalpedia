-- Prove2me | Theorems.hex_5f.hex_ae.Thm_UpperTheory_V_Z_J_D_Dc_indepOf
-- name    : UpperTheory.V.Z.J.D.Dc.indepOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:48:42.162914+00:00
-- url     : https://prove2.me/theorems/5fae2051-0776-5cc4-9aee-6d8e35118672
-- title:
--   Dc: indep Of
-- statement:
--   The Dc construction uses the indep Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/DecompA.lean#L189-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/DecompA.lean#L189-L198

import Definitions.hex_4f.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_IsTheta
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_05.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsNondegenerateRightInvariantFormOfCompactQu
import Definitions.hex_2e.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UnitaryAdelicGroupTopology
import Definitions.hex_e7.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsCompactFundamentalSetUnitary
import Definitions.hex_f7.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsEquivariantProjectionsOfSumIrreducible
import Definitions.hex_97.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemISupAutomorphicRepsOfInvariantForm
import Definitions.hex_78.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_DecompA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.J UpperTheory.V.Z.J.D UpperTheory.V.Z.J.D.Dc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n m : ℕ} {Y D : Type} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup D] [Module ℂ D]

theorem UpperTheory.V.Z.J.D.Dc.indepOf {M N J K : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (σ : J → Submodule ℂ N)
    (hind : iSupIndep σ) (Yv : J → Submodule ℂ M) (Tt : K → M →ₗ[ℂ] N) (hY : ∀ i, ∀ y ∈ Yv i, ∀ t, Tt t y ∈ σ i)
    (hsep : ∀ i, ∀ y ∈ Yv i, (∀ t, Tt t y = 0) → y = 0) : iSupIndep Yv := by sorry
