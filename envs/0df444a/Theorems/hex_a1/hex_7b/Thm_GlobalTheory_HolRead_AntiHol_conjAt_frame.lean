-- Prove2me | Theorems.hex_a1.hex_7b.Thm_GlobalTheory_HolRead_AntiHol_conjAt_frame
-- name    : GlobalTheory.HolRead.AntiHol.conjAt_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:08:50.625649+00:00
-- url     : https://prove2.me/theorems/a17b2833-e9e8-5200-aba3-77bf7ad8b3b6
-- title:
--   Anti Hol: conj At frame
-- statement:
--   The Anti Hol construction uses the conj At frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicExtremalNegativeFirst.lean#L181-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicExtremalNegativeFirst.lean#L181-L192

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_62.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorAnnihilatedStatement
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicExtremalNegativeFirst
import Theorems.hex_56.hex_33.Thm_P2M_Formalism_L2_Indef_Examples__conjAt_6819ae325d9e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.AntiHol
variable {D : D7} (θ : InfFam D) (V : HSp D)
variable {V} {S : D.what₂.Tau → SPar} (M : DSModel V S)

theorem GlobalTheory.HolRead.AntiHol.conjAt_frame (ρ : D.what₂.Tau) (W : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    conjAt V ρ ((M.fr ρ)⁻¹ * W * M.fr ρ) =
      (M.fr ρ)⁻¹ * (-(Formalism.REAL.Jm (M.ε ρ) * Wᴴ * Formalism.REAL.Jm (M.ε ρ))) * M.fr ρ := by sorry
