-- Prove2me | Theorems.hex_a2.hex_08.Thm_GlobalTheory_Cusp_mapH_mem_parab
-- name    : GlobalTheory.Cusp.mapH_mem_parab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:16:25.583878+00:00
-- url     : https://prove2.me/theorems/a208fd49-ca83-541b-b3c3-b9db01fb0c76
-- title:
--   Cusp: map H mem parab
-- statement:
--   The Cusp construction uses the map H mem parab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L282-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L282-L283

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
variable (hc : CMData F E) (V : HSpace E) (R : Type) [CommRing R] [Algebra F R]
variable {hc V R} {A B W : Submodule E V.V} {g : HA R hc.sig V.gram}
variable {R' : Type} [CommRing R'] [Algebra F R']

theorem GlobalTheory.Cusp.mapH_mem_parab (φ : R →ₐ[F] R') (hg : g ∈ parab hc V R W) : mapH hc.sig V.gram φ g ∈ parab hc V R' W := by sorry
