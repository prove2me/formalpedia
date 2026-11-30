-- Prove2me | Theorems.hex_af.hex_1f.Thm_P2M_PositivityTheory_HtPt_Ga_h_mem_om__8f02510cf154
-- name    : P2M_PositivityTheory_HtPt_Ga_h_mem_om__8f02510cf154
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:03:06.913854+00:00
-- url     : https://prove2.me/theorems/af1f066d-1d63-484d-8deb-a3a0f75da2ff
-- title:
--   P2 M Positivity Theory Ht Pt Ga h mem om  8f02510cf154: P2 M Positivity Theory Ht Pt Ga h mem om  8f02510cf154
-- statement:
--   The P2 M Positivity Theory Ht Pt Ga h mem om  8f02510cf154 construction uses the P2 M Positivity Theory Ht Pt Ga h mem om  8f02510cf154 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GaSurj.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GaSurj.lean#L18-L19

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_17.hex_d6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ga
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  (D : HTChart A K c p R N Ω)

theorem P2M_PositivityTheory_HtPt_Ga_h_mem_om__8f02510cf154 (x : Fin N → 𝓞 E) : D.h x ∈ D.om' := by sorry

alias «PositivityTheory».«HtPt».«Ga».«h_mem_om'» := P2M_PositivityTheory_HtPt_Ga_h_mem_om__8f02510cf154
