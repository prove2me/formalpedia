-- Prove2me | Theorems.hex_5b.hex_2c.Thm_GlobalTheory_CompanionTheory_SaGen_CompactSingles_SUSupp_add
-- name    : GlobalTheory.CompanionTheory.SaGen.CompactSingles.SUSupp_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:12:52.38313+00:00
-- url     : https://prove2.me/theorems/5b2ca963-1610-5a52-9bec-86a339162e25
-- title:
--   Compact Singles: SUSupp add
-- statement:
--   The Compact Singles construction uses the SUSupp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactSpecialUnitarySupport.lean#L118-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactSpecialUnitarySupport.lean#L118-L150

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Definitions.hex_47.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSpecialUnitarySupport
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.CompactSingles
open GlobalTheory.CompanionTheory.StrongApproxSub GlobalTheory.CompanionTheory.Sa2Prod
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}

theorem GlobalTheory.CompanionTheory.SaGen.CompactSingles.SUSupp_add (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E) {a b : AF F} (ha : a * a = a) (hb : b * b = b)
    (hab : a * b = 0) :
    SUSupp σ J (a + b) = (fun p : HA (AF F) σ J × HA (AF F) σ J => p.1 * p.2) '' (SUSupp σ J a ×ˢ SUSupp σ J b) := by sorry
