-- Prove2me | Theorems.hex_94.hex_90.Thm_GlobalTheory_HolRead_AntiHol_Rder_conj
-- name    : GlobalTheory.HolRead.AntiHol.Rder_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:09:21.219132+00:00
-- url     : https://prove2.me/theorems/9490d612-fe3b-5025-84a7-dc42bde3afc4
-- title:
--   Anti Hol: Rder conj
-- statement:
--   The Anti Hol construction uses the Rder conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicExtremalNegativeFirst.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicExtremalNegativeFirst.lean#L147-L149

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

theorem GlobalTheory.HolRead.AntiHol.Rder_conj (ρ : D.what₂.Tau) (X : Matrix (Fin V.rank) (Fin V.rank) ℂ) (φ : GA D V → ℂ) (g : GA D V) :
    Rder θ V ρ X (fun g => starRingEnd ℂ (φ g)) g = starRingEnd ℂ (Rder θ V ρ X φ g) := by sorry
