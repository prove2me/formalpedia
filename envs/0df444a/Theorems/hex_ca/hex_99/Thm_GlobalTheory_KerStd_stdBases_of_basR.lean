-- Prove2me | Theorems.hex_ca.hex_99.Thm_GlobalTheory_KerStd_stdBases_of_basR
-- name    : GlobalTheory.KerStd.stdBases_of_basR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:19:45.053938+00:00
-- url     : https://prove2.me/theorems/ca9934d2-2228-5a7b-b6d4-23374fd885c4
-- title:
--   Ker Std: std Bases of bas R
-- statement:
--   The Ker Std construction uses the std Bases of bas R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsStandardBasesLatticeAtPlaceOfAdaptedBases.lean#L228-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsStandardBasesLatticeAtPlaceOfAdaptedBases.lean#L228-L247

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormTauEmbPosPlConjEq
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartnerPlaceInvolutiveNormConjEqStatement
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsStandardBasesLatticeAtPlaceOfAdaptedBases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.KerStd
open GlobalTheory.KerStd.AdBas

theorem GlobalTheory.KerStd.stdBases_of_basR : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (N : ℕ)
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E), L.FG →
    (∀ τ, GL3Columns.BasR D lam τ L ((P τ).map (tauEmb D lam τ))) →
    (∀ τ τ', Formalism.L2.Ker.ConjPr lam τ τ' → P τ' = Formalism.L2.Ker.dualM (P τ)) → StdBases D lam L P := by sorry
