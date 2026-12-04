-- Prove2me | Theorems.hex_89.hex_76.Thm_GlobalTheory_UnitFrameReal_gram_eq
-- name    : GlobalTheory.UnitFrameReal.gram_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:25:56.158821+00:00
-- url     : https://prove2.me/theorems/89765283-cd16-5dfc-aa99-8978750d3f5b
-- title:
--   Unit Frame Real: gram eq
-- statement:
--   The Unit Frame Real construction uses the gram eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameUnitCorrespondence.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameUnitCorrespondence.lean#L14-L27

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ae.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameUnitCorrespondence
import Theorems.hex_95.hex_fd.Thm_Formalism_L2_Pj_FJ_gram_eq
import Theorems.hex_16.hex_98.Thm_Formalism_L2_Pj_gram_eq
import Theorems.hex_fa.hex_7b.Thm_GlobalTheory_Published_gram_eq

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
open GlobalTheory GlobalTheory.UnitFrameReal

theorem GlobalTheory.UnitFrameReal.gram_eq {D : D7} (V : HSp D) (X : Data D.host.E V.rank) (hW : ModelW V rfl X) (ρ : D.what₂.Tau)
    (z : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    gram (tauE D ρ) X.Gm z = -(zᴴ * gramAt D V ρ * z)ᵀ := by sorry
