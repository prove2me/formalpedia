-- Prove2me | Theorems.hex_90.hex_f9.Thm_GlobalTheory_CompanionTheory_PlaneSA_TwoQ_closure_norm_one_subtype
-- name    : GlobalTheory.CompanionTheory.PlaneSA.TwoQ.closure_norm_one_subtype
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:07:18.980638+00:00
-- url     : https://prove2.me/theorems/90f9df2f-cd22-5df4-87e5-8394e2f8deb3
-- title:
--   Two Q: closure norm one subtype
-- statement:
--   The Two Q construction uses the closure norm one subtype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean#L447-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneApproxOfQuaternionApprox.lean#L447-L456

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.TwoQ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.TwoQ.closure_norm_one_subtype {s : Pl F} {x : Q d β (AF F)} (hx : qn x = 1) (hcl : x ∈ closure (SAQ d β s)) :
    (⟨x, hx⟩ : {x : Q d β (AF F) // qn x = 1}) ∈
      closure (Subtype.val ⁻¹' SAQ d β s : Set {x : Q d β (AF F) // qn x = 1}) := by sorry
