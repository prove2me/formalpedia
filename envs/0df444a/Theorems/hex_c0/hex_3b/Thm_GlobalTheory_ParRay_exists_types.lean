-- Prove2me | Theorems.hex_c0.hex_3b.Thm_GlobalTheory_ParRay_exists_types
-- name    : GlobalTheory.ParRay.exists_types
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:00:39.283591+00:00
-- url     : https://prove2.me/theorems/c03b4040-ad58-5ff3-b955-49d12110f365
-- title:
--   Par Ray: exists types
-- statement:
--   The Par Ray construction uses the exists types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypes.lean#L18-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypes.lean#L18-L58

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FillPreservesIdempotent
import Definitions.hex_df.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOfFinOrderFbar
import Definitions.hex_d0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldHostConductorIsRayClassFieldStatement
import Definitions.hex_6e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParRay
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.ParRay.exists_types : GlobalTheory.Published.RayClassFieldSt → GlobalTheory.Published.ChebotarevDegreeOne → ∀ (D : D7) (hE : IsEmpty D.nd.Loc)
    (jE : D.host.E →+* Qb) (Pl : PlSide D), (∀ k, IsRayPrime (KQbar D jE) (D.host.QS * D.host.q * D.host.d) (D.host.g k)) →
    ∃ X h1 h0, X.tg = D.ntypes.tg ∧ X.teichC = D.ntypes.teichC ∧ X.eSer = D.ntypes.eSer ∧ X.cenAmb = D.ntypes.cenAmb ∧
      X.cenMt = D.ntypes.cenMt ∧ Nonempty (ParSide (setTy D hE X h1 h0) jE) ∧
      (Nonempty (GrpSide D) → IotaOk (setTy D hE X h1 h0) ⟨Pl.ι, Pl.ι_w, Pl.plB, Pl.plB_eq, Pl.plκ⟩) := by sorry
