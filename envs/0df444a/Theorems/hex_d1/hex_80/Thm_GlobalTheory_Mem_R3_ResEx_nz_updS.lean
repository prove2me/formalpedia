-- Prove2me | Theorems.hex_d1.hex_80.Thm_GlobalTheory_Mem_R3_ResEx_nz_updS
-- name    : GlobalTheory.Mem.R3.ResEx.nz_updS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T07:25:23.041267+00:00
-- url     : https://prove2.me/theorems/d180d720-94e2-5d64-a5cd-4252324c57fd
-- title:
--   Res Ex: nz upd S
-- statement:
--   The Res Ex construction uses the nz upd S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IntertwinersExistScalarUpdateInvariant.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IntertwinersExistScalarUpdateInvariant.lean#L39-L44

import Mathlib
import Definitions.hex_f6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ComplexSidePlacesIffMemNonzeroIndexPlaces
import Definitions.hex_f6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeoHalfUpd
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_e2.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IntertwinersExistScalarUpdateInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.ResEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem.R3.Res
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T T' : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 2000000

theorem GlobalTheory.Mem.R3.ResEx.nz_updS (R : RealDat3 D A3 Ks) (F : Face3 D A3) (k l) (F0 : HeightOneSpectrum (𝓞 D.what₂.LL) → Fin D.R.m → ℝ)
    (w : HeightOneSpectrum (𝓞 D.what₂.LL)) :
    (∃ j, NzAt (R.updS k l) F F0 j w ∨ NzAt (R.updS k l) F F0 j (Formalism.DivisionValues.conjPl w)) ↔
      ∃ j, NzAt R F F0 j w ∨ NzAt R F F0 j (Formalism.DivisionValues.conjPl w) := by sorry
