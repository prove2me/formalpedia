-- Prove2me | Theorems.hex_c5.hex_93.Thm_GlobalTheory_T_intAt_scaled_baseCosetRep_of_adTie
-- name    : GlobalTheory.T.intAt_scaled_baseCosetRep_of_adTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T05:07:31.761523+00:00
-- url     : https://prove2.me/theorems/c593e4d0-7225-539d-9e26-ab76b62bb606
-- title:
--   T: int At scaled base Coset Rep of ad Tie
-- statement:
--   The T construction uses the int At scaled base Coset Rep of ad Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BaseCosetRepIntegralAfterScalingAtBadPrimeStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BaseCosetRepIntegralAfterScalingAtBadPrimeStatement.lean#L10-L14

import Mathlib
import Definitions.hex_e6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseCosetRepIntegralAfterScalingAtBadPrime
import Mathlib
import Definitions.hex_d4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLatBack
import Definitions.hex_f5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumInvariantCBHomTwistPrimes
import Definitions.hex_e2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseCosetRepIntegralAfterScalingAtBadPrimeStatement
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.intAt_scaled_baseCosetRep_of_adTie : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : Formalism.MainNotions.G.Inst D L) (Gl : Formalism.MainNotions.G.LatInst D) (Kc : Formalism.MainNotions.G.Consts) (Y : DivX D) (cX : ExtraC)
    (ex : Extra D L hT Gi Gl Kc Y cX) (t : Formalism.L2.Ker.KerEntTied ex) (u : D.what₂.Word) (μ : D.what₂.Tup) (St : ChainCharts D u μ) (A : AdData t u μ St)
    (dtU : (letI := D.host.cmStar; Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm) →* D.Dt) (a : 𝓞 D.host.E), AdPins A dtU → AdTie A dtU a → ∀ (β : (St (t.m2 + 1) (cpl_lt t μ).le).Ch) (P : SB t μ) (l : Fin (D.R.N (t.m2 + 1))),
    IntAt P.1 ((qOf P.1 : t.X.E) ^ (if P.1 ∈ t.Pr.vGs then 1 else (t.cst μ).M) * A.y0 β P l) := by sorry
