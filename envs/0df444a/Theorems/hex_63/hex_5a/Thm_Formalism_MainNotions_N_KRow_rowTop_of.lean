-- Prove2me | Theorems.hex_63.hex_5a.Thm_Formalism_MainNotions_N_KRow_rowTop_of
-- name    : Formalism.MainNotions.N.KRow.rowTop_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:52:03.29138+00:00
-- url     : https://prove2.me/theorems/635a5d07-a4f1-57ed-9ca6-0e4ccf3b44a4
-- title:
--   KRow: row Top of
-- statement:
--   The KRow construction uses the row Top of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RowTopOf.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RowTopOf.lean#L29-L44

import Definitions.hex_2c.hex_04.Def_Formalism_AdmissibleDesigns_FiniteClassesRowEqGeneric
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_0b.hex_25.Def_Formalism_AdmissibleDesigns_RowTopOf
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KRow
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.BasicNotions Formalism.RepresentationBoundsCohomology.FIN Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  [TopologicalSpace (FractionRing (D.nd.O i))] [IsTopologicalAddGroup (FractionRing (D.nd.O i))]
  [ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i))] [IsDiscreteValuationRing (D.nd.O i)]
  (VT' : ℕ → Type)
  [∀ w, AddCommGroup (VT' w)] [∀ w, TopologicalSpace (VT' w)] [∀ w, Module (FractionRing (D.nd.O i)) (VT' w)]
  {T₁ : Type} [AddCommGroup T₁] [Module (D.nd.O i) T₁] [TopologicalSpace T₁]

theorem Formalism.MainNotions.N.KRow.rowTop_of
    (hT : ∀ n ∈ K.rowsN i dc, ∀ hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i),
      KBKa.TopMatch (eK (D.nbr i _ hn)) (VT' n))
    (h1 : RowTop1 i dc (T₁ := T₁)) : RowTop i dc VT' (T₁ := T₁) := by sorry
