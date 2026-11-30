-- Prove2me | Theorems.hex_90.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_EigMap_iSupIndep_eigSp
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.EigMap.iSupIndep_eigSp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:50:28.427359+00:00
-- url     : https://prove2.me/theorems/90b612f5-0403-51e8-b867-d05d5e29ff51
-- title:
--   Eig Map: i Sup Indep eig Sp
-- statement:
--   The Eig Map construction uses the i Sup Indep eig Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenComponentMapCompat.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenComponentMapCompat.lean#L54-L56

import Mathlib
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_64.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenComponentMapCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.EigMap
open GlobalTheory.CompanionTheory.Ar
variable {k V O : Type} [Field k] [AddCommGroup V] [Module k V] [CommRing O]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.EigMap.iSupIndep_eigSp (ρ : O →+* Module.End k V) : iSupIndep (fun σ : O →+* k => eigSp ρ σ) := by sorry
