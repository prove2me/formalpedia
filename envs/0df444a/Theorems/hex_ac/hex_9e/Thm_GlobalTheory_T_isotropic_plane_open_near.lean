-- Prove2me | Theorems.hex_ac.hex_9e.Thm_GlobalTheory_T_isotropic_plane_open_near
-- name    : GlobalTheory.T.isotropic_plane_open_near
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:41:35.182503+00:00
-- url     : https://prove2.me/theorems/ac9e086d-cabf-54a7-8c7a-f83bb7cbf06c
-- title:
--   T: isotropic plane open near
-- statement:
--   The T construction uses the isotropic plane open near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNearStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNearStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b5.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNear
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_7b.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isotropic_plane_open_near : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ {M : ℕ} (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ {K : Type} [NontriviallyNormedField K] [ProperSpace K] [Algebra F K], IsoAt K σ J → ∃ a₀ b₀ : Fin M → K ⊗[F] E, ∀ᶠ p in nhds (a₀, b₀), IsoPlane K σ J p.1 p.2 := by sorry
