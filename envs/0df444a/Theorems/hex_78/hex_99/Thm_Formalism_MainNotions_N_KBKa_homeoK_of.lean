-- Prove2me | Theorems.hex_78.hex_99.Thm_Formalism_MainNotions_N_KBKa_homeoK_of
-- name    : Formalism.MainNotions.N.KBKa.homeoK_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:45:06.395197+00:00
-- url     : https://prove2.me/theorems/7899ed80-5f3b-5917-8411-4fd1cb4f6e49
-- title:
--   KBKa: homeo K of
-- statement:
--   The KBKa construction uses the homeo K of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HomeoKOf.lean#L20-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HomeoKOf.lean#L20-L50

import Definitions.hex_3b.hex_d5.Def_Formalism_AdmissibleDesigns_CycMatchRec
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_01.hex_d1.Def_Formalism_AdmissibleDesigns_HomeoKOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Classical Topology
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O) [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)]

theorem Formalism.MainNotions.N.KBKa.homeoK_of (hF : IsOpenEmbedding (algebraMap O (FractionRing O))) : HomeoK (eK Bw) := by sorry
