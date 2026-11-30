-- Prove2me | Theorems.hex_b6.hex_13.Thm_P2M_GlobalTheory_CompanionTheory_Ar_FrameRebase_sabRebase___231d6d5d381f
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_FrameRebase_sabRebase___231d6d5d381f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:31:18.759302+00:00
-- url     : https://prove2.me/theorems/b6135f73-d856-5ca6-ae92-033a1d9c7ccb
-- title:
--   P2 M Global Theory Companion Theory Ar Frame Rebase sab Rebase   231d6d5d381f: P2 M Global Theory Companion Theory Ar Frame Rebase sab Rebase   231d6d5d381f
-- statement:
--   The P2 M Global Theory Companion Theory Ar Frame Rebase sab Rebase   231d6d5d381f construction uses the P2 M Global Theory Companion Theory Ar Frame Rebase sab Rebase   231d6d5d381f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeComponentTwistAutomorphism.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeComponentTwistAutomorphism.lean#L17-L20

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_50.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistModelsCommonPointStatement
import Definitions.hex_40.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsoTransportStatement
import Definitions.hex_d0.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCompatibleLieModelStatement
import Definitions.hex_7a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueEquivStatement
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_a7.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistAutomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FrameRebase

theorem P2M_GlobalTheory_CompanionTheory_Ar_FrameRebase_sabRebase___231d6d5d381f {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' : Scheme.{0}}
    {t' : SAB H S'} {t : SAB H S} {f f' : S' ⟶ S} (m : SABMap t' t f) (h : f = f') :
    (sabRebase m h).φ = m.φ := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«FrameRebase».«sabRebase_φ» := P2M_GlobalTheory_CompanionTheory_Ar_FrameRebase_sabRebase___231d6d5d381f
