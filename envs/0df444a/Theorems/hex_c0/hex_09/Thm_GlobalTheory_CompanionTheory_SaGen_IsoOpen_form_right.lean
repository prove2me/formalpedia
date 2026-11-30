-- Prove2me | Theorems.hex_c0.hex_09.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_form_right
-- name    : GlobalTheory.CompanionTheory.SaGen.IsoOpen.form_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:02:14.730082+00:00
-- url     : https://prove2.me/theorems/c0098306-68a8-5aa0-945c-87b8eda2db1d
-- title:
--   Iso Open: form right
-- statement:
--   The Iso Open construction uses the form right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNear.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNear.lean#L23-L28

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_b5.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.IsoOpen
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)

theorem GlobalTheory.CompanionTheory.SaGen.IsoOpen.form_right (p q : R) (a b w : Fin M → R) :
    Formalism.UG.hform c Jm w (p • a + q • b) =
      p * Formalism.UG.hform c Jm w a + q * Formalism.UG.hform c Jm w b := by sorry
