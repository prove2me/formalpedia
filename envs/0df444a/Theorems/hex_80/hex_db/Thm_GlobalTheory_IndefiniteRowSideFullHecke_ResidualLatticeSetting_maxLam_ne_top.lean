-- Prove2me | Theorems.hex_80.hex_db.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ResidualLatticeSetting_maxLam_ne_top
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting.maxLam_ne_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:48:23.586974+00:00
-- url     : https://prove2.me/theorems/80db4966-71a4-5d75-acdc-5184b5515fc1
-- title:
--   Residual Lattice Setting: max Lam ne top
-- statement:
--   The Residual Lattice Setting construction uses the max Lam ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ResidualLatticeSetting.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ResidualLatticeSetting.lean#L30-L45

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_ad.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTameInertiaElementAtTwistPrime
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualLatticeSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)

theorem GlobalTheory.IndefiniteRowSideFullHecke.ResidualLatticeSetting.maxLam_ne_top (i : X.Tw) (M : ℕ) (ι : Type) : maxLam X i M ι ≠ ⊤ := by sorry
