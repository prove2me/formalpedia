-- Prove2me | Theorems.hex_d3.hex_5c.Thm_GlobalTheory_Cusp_IsoFlag_unip_single_le
-- name    : GlobalTheory.Cusp.IsoFlag.unip_single_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:14:16.767296+00:00
-- url     : https://prove2.me/theorems/d35cb441-ea2c-557c-90e5-0eebb45f4e21
-- title:
--   Iso Flag: unip single le
-- statement:
--   The Iso Flag construction uses the unip single le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L502-L508
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L502-L508

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open GlobalTheory.Cusp.IsoFlag
variable {V : HSpace E} (𝔉 : IsoFlag V)
variable (hc : CMData F E) (R : Type) [CommRing R] [Algebra F R]
variable {𝔉 hc R} {g : HA R hc.sig V.gram}
variable (𝔉 hc R)
variable {W : Submodule E V.V} (hW : IsIsotropic V W)

theorem GlobalTheory.Cusp.IsoFlag.unip_single_le {i : Fin (𝔉.k + 1)} (hi : i ≠ 0) : (single (𝔉.isIsotropic hi)).unip hc R ≤ 𝔉.unip hc R := by sorry
