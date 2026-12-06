-- Prove2me | Theorems.hex_d4.hex_24.Thm_GlobalTheory_HolRead_AntiHol_conj_killed
-- name    : GlobalTheory.HolRead.AntiHol.conj_killed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:08:41.671541+00:00
-- url     : https://prove2.me/theorems/d424e1ff-c6a7-57f1-9199-57b453b4729d
-- title:
--   Anti Hol: conj killed
-- statement:
--   The Anti Hol construction uses the conj killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicExtremalNegativeFirst.lean#L194-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicExtremalNegativeFirst.lean#L194-L229

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_62.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorAnnihilatedStatement
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicExtremalNegativeFirst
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

theorem GlobalTheory.HolRead.AntiHol.conj_killed (ρ : D.what₂.Tau) (a b : Fin V.rank) (φ : GA D V → ℂ)
    (h : RderC θ V ρ ((M.fr ρ)⁻¹ * Matrix.single b a 1 * M.fr ρ) φ = 0) :
    RderC θ V ρ ((M.fr ρ)⁻¹ * Matrix.single a b 1 * M.fr ρ) (fun g => starRingEnd ℂ (φ g)) = 0 := by sorry
