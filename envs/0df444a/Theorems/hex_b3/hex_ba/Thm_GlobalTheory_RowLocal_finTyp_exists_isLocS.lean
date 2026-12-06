-- Prove2me | Theorems.hex_b3.hex_ba.Thm_GlobalTheory_RowLocal_finTyp_exists_isLocS
-- name    : GlobalTheory.RowLocal.finTyp_exists_isLocS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:42:47.317489+00:00
-- url     : https://prove2.me/theorems/b3ba44a3-7b35-5f3f-8567-b800ca74d52d
-- title:
--   Row Local: fin Typ exists is Loc S
-- statement:
--   The Row Local construction uses the fin Typ exists is Loc S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsotypicRowLocalSplitExists.lean#L116-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsotypicRowLocalSplitExists.lean#L116-L134

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_b2.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinTypInvariantFormOfIsotIn
import Definitions.hex_81.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecompositionStatement
import Definitions.hex_b0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubspaceTrivialOutsideSplitPlacStatement
import Definitions.hex_95.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNhdsOnePrincipalCongruenceSplitPlace
import Definitions.hex_d2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionRealSubfieldRingEquiv
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponent
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsotypicRowLocalSplitExists
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RowLocal

theorem GlobalTheory.RowLocal.finTyp_exists_isLocS : ∀ (D : D7) (rep : D.what₂.FT → NG.FinTyp D.host.E D.R.r) (j : ℕ) (_ : RowMod D rep j) (σ : D.what₂.FT), D.what₂.isot j σ ≠ ⊥ → ∀ s : SplitPlace D.host.E, ∃ τ, IsLocS (rep σ).S s τ := by sorry
