-- Prove2me | Theorems.hex_b6.hex_1c.Thm_P2M_Formalism_MainNotions_N_KLat_repL__apply_8472d186a3cc
-- name    : P2M_Formalism_MainNotions_N_KLat_repL__apply_8472d186a3cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:36:13.006978+00:00
-- url     : https://prove2.me/theorems/b61c39b8-28bb-5996-bf73-0f24a08183f0
-- title:
--   P2 M Formalism Main Notions N KLat rep L  apply 8472d186a3cc: P2 M Formalism Main Notions N KLat rep L  apply 8472d186a3cc
-- statement:
--   The P2 M Formalism Main Notions N KLat rep L  apply 8472d186a3cc construction uses the P2 M Formalism Main Notions N KLat rep L  apply 8472d186a3cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean#L103-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean#L103-L104

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : Type} [Fintype n] [DecidableEq n]
variable {Γ : Type} [Group Γ]

theorem P2M_Formalism_MainNotions_N_KLat_repL__apply_8472d186a3cc (ε : Γ →* Oˣ) (M : Γ →* Matrix n n O) (g : Γ) (v : n → O) :
    repL' ε M g v = ((ε g : Oˣ) : O) • ((M g⁻¹)ᵀ *ᵥ v) := by sorry

alias «Formalism».«MainNotions».«N».«KLat».«repL'_apply» := P2M_Formalism_MainNotions_N_KLat_repL__apply_8472d186a3cc
