-- Prove2me | Theorems.hex_4f.hex_d3.Thm_P2M_Formalism_MainNotions_N_KBKa_cycZ_eq__Q_7d62da2ef521
-- name    : P2M_Formalism_MainNotions_N_KBKa_cycZ_eq__Q_7d62da2ef521
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:43:25.282166+00:00
-- url     : https://prove2.me/theorems/4fd32dac-2d13-5406-bf70-7944b65555fc
-- title:
--   P2 M Formalism Main Notions N KBKa cyc Z eq  Q 7d62da2ef521: P2 M Formalism Main Notions N KBKa cyc Z eq  Q 7d62da2ef521
-- statement:
--   The P2 M Formalism Main Notions N KBKa cyc Z eq  Q 7d62da2ef521 construction uses the P2 M Formalism Main Notions N KBKa cyc Z eq  Q 7d62da2ef521 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CycMatchRec.lean#L20-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CycMatchRec.lean#L20-L66

import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_3b.hex_d5.Def_Formalism_AdmissibleDesigns_CycMatchRec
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.MainNotions.N.KHf
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  [IsAlgClosure E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O]
  [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O) (P : LocPrime l)

theorem P2M_Formalism_MainNotions_N_KBKa_cycZ_eq__Q_7d62da2ef521 (g : ↥(GK Bw.Kw)) :
    ((ReciprocityTheory.Gal.cycZ (F := E) (Ω := Ω) l ((Br.ι Bw g : Gw) : Ω ≃ₐ[E] Ω) : ℤ_[l]) : ℚ_[l]) =
      ((P.χQ (g : GQ l) : ℚ_[l]ˣ) : ℚ_[l]) := by sorry

alias «Formalism».«MainNotions».«N».«KBKa».«cycZ_eq_χQ» := P2M_Formalism_MainNotions_N_KBKa_cycZ_eq__Q_7d62da2ef521
