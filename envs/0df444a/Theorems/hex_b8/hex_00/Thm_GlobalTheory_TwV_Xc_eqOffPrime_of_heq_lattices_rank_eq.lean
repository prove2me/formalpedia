-- Prove2me | Theorems.hex_b8.hex_00.Thm_GlobalTheory_TwV_Xc_eqOffPrime_of_heq_lattices_rank_eq
-- name    : GlobalTheory.TwV.Xc.eqOffPrime_of_heq_lattices_rank_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:49:31.774434+00:00
-- url     : https://prove2.me/theorems/b8009a7c-a352-5243-8ca1-1bd60cd3e1ab
-- title:
--   Xc: eq Off Prime of heq lattices rank eq
-- statement:
--   The Xc construction uses the eq Off Prime of heq lattices rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EqOffPrimeKernelLatticesOfAgreeAway.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EqOffPrimeKernelLatticesOfAgreeAway.lean#L13-L19

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_9a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeEqAwayFromPrimeOfAgreeOffPlaceStatement
import Definitions.hex_79.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleChartEqOfSameComponentStatement
import Definitions.hex_51.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointsAgreeAwayOfLatticeTuplesAgreeAwayStatement
import Definitions.hex_d2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOffPrimeKernelLatticesOfAgreeAway
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 4000000
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc

theorem GlobalTheory.TwV.Xc.eqOffPrime_of_heq_lattices_rank_eq {D : D7} {P : HeightOneSpectrum (𝓞 D.host.E)} {n m : ℕ} (h : n = m)
    {A B : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} {A' B' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)}
    (ha : HEq A A') (hb : HEq B B') (h' : GL3Theta.EqOff D P A' B') : GL3Theta.EqOff D P A B := by sorry
