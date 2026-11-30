-- Prove2me | Theorems.hex_84.hex_44.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__CentreOver_isClosed_cartAt_e59396769268
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__CentreOver_isClosed_cartAt_e59396769268
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T00:03:46.862602+00:00
-- url     : https://prove2.me/theorems/84447cf7-8a3a-4070-a3c0-a99eab4b945a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Centre Over is Closed cart At e59396769268: P2 M Global Theory Companion Theory Hypotheses  Centre Over is Closed cart At e59396769268
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Centre Over is Closed cart At e59396769268 construction uses the P2 M Global Theory Companion Theory Hypotheses  Centre Over is Closed cart At e59396769268 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsClosedCartierLocusSupport.lean#L75-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsClosedCartierLocusSupport.lean#L75-L109

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_b3.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EffCartierIffForallCartAt
import Definitions.hex_78.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocPrincipalSpan
import Definitions.hex_9e.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConormalFiniteProjectiveOfSmoothStatement
import Definitions.hex_6a.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocallyPrincipalOfConormalRankOneStatement
import Definitions.hex_df.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConormalRankOneOfLocallyPrincipalStatement
import Definitions.hex_bd.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocallyPrincipalOfCartierAtStatement
import Definitions.hex_8f.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CartierAtOfLocallyPrincipalStatement
import Definitions.hex_83.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSmoothAffinePresentationPairStatement
import Definitions.hex_52.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsClosedCartierLocusSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.CompanionTheory.Hypotheses₂.CentreOver
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.CentreOver

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__CentreOver_isClosed_cartAt_e59396769268 : ∀ {k : Type} [Field k] {X : Scheme.{0}} (g : X ⟶ Sp k) (Z : X.IdealSheafData), Smooth g → IsIntegral X → Smooth (Z.subschemeι ≫ g) → IsClosed {x : X | x ∈ Z.support ∧ CartAt Z x} ∧ IsClosed {x : X | x ∈ Z.support ∧ ¬ CartAt Z x} := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«CentreOver».«isClosed_cartAt» := P2M_GlobalTheory_CompanionTheory_Hypotheses__CentreOver_isClosed_cartAt_e59396769268
