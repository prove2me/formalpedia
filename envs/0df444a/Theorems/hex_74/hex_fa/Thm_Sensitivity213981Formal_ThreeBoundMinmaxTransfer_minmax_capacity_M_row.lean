-- Prove2me | Theorems.hex_74.hex_fa.Thm_Sensitivity213981Formal_ThreeBoundMinmaxTransfer_minmax_capacity_M_row
-- name    : Sensitivity213981Formal.ThreeBoundMinmaxTransfer.minmax_capacity_M_row
-- status  : Proved
-- author  : @yousofy
-- created : 2026-10-26T20:26:00.938862+00:00
-- url     : https://prove2.me/theorems/74fa6821-8c20-4757-86dd-68a6e1562157
-- title:
--   minmax capacity M row — Boolean sensitivity certificate
-- statement:
--   The following universally quantified assertion holds for the finite sets, Boolean families, tournament data, and profile coordinates defined in the imported interfaces. Each binder specifies the domain of its variable, and bracketed conditions specify finite or ordered structures.
--
--   $$
--   \forall L:\mathcal U,\quad \forall I:\mathcal U,\quad \forall V:\mathcal U,\quad \bigl[\operatorname{LinearOrder}\bigl(L\bigr)\bigr]\;\bigl[\mathrm{finite}(I)\bigr]\;\bigl[\mathrm{finite}(V)\bigr]\;\forall S:\operatorname{Witness.Stage}\bigl(L, I, V\bigr),\quad \forall F:\left(L\to \left(\left(I\to \mathbb B\right)\to \mathbb B\right)\right),\quad \bigl(\operatorname{Profiles.Nested}\bigl(F\bigr)\Longrightarrow \forall i:L,\quad \forall j:L,\quad \forall P:\operatorname{MinmaxTransfer.PairData}\bigl(S, F, i, j\bigr),\quad \forall \mathit{gk}:L,\quad \bigl(\bigl(\mathit{gk} \le \operatorname{Stage.guard}\bigl(S, j\bigr)\bigr)\Longrightarrow \forall x:\left(V\times \mathbb B\times I\to \mathbb B\right),\quad \forall v:V,\quad \forall \mathit{da}:\mathbb N,\quad \forall \mathit{db}:\mathbb N,\quad \forall \mathit{degree}:\mathbb N,\quad \forall \mathit{target}:\mathbb N,\quad \forall \mathit{gap}:\mathbb N,\quad \forall a:\mathbb N,\quad \forall p:\mathbb N,\quad \bigl(\bigl(|\operatorname{Witness.failed}\bigl(S, F, j, x, v\bigr)| \le \mathit{db}\bigr)\Longrightarrow \bigl(\bigl(\mathit{db} \le \operatorname{Stage.tolerance}\bigl(S, j\bigr)\bigr)\Longrightarrow \bigl(\bigl(\operatorname{MinmaxTransfer.mm}\bigl(F, \operatorname{PairData.strongLower}\bigl(P, \mathit{db}\bigr), \operatorname{PairData.strongUpper}\bigl(P, \mathit{db}\bigr), \operatorname{Witness.child}\bigl(x, v, \mathsf{false}\bigr), \operatorname{Witness.child}\bigl(x, v, \mathsf{true}\bigr)\bigr) = \mathsf{true}\bigr)\Longrightarrow \bigl(\bigl(\mathit{da} \le \operatorname{Stage.tolerance}\bigl(S, i\bigr)\bigr)\Longrightarrow \bigl(\bigl(\mathit{db} \le \mathit{da}\bigr)\Longrightarrow \bigl(\bigl(\operatorname{MinmaxTransfer.mm}\bigl(F, \operatorname{PairData.weakLower}\bigl(P, \mathit{da}\bigr), \operatorname{PairData.weakUpper}\bigl(P, \mathit{da}\bigr), \operatorname{Witness.child}\bigl(x, v, \mathsf{false}\bigr), \operatorname{Witness.child}\bigl(x, v, \mathsf{true}\bigr)\bigr) = \mathsf{true}\bigr)\Longrightarrow \bigl(\bigl(|\operatorname{Positive.outgoing}\bigl(S, v\bigr)| = \mathit{degree}\bigr)\Longrightarrow \bigl(\bigl(|\operatorname{MinmaxTransfer.mmTargetBits}\bigl(F, \operatorname{PairData.weakLower}\bigl(P, \mathit{db}\bigr), \operatorname{PairData.weakUpper}\bigl(P, \mathit{db}\bigr), x, v\bigr)| \le \mathit{target}\bigr)\Longrightarrow \bigl(\bigl(\mathit{gap} \le \bigl(|\operatorname{Conditional.guardFailures}\bigl(S, F, \mathit{gk}, x, v\bigr)|-|\operatorname{Witness.failed}\bigl(S, F, j, x, v\bigr)|\bigr)\bigr)\Longrightarrow \bigl(\operatorname{Profiles.ABound}\bigl(F, \operatorname{Stage.guard}\bigl(S, j\bigr), \operatorname{Stage.guard}\bigl(S, i\bigr), a\bigr)\Longrightarrow \bigl(\operatorname{Profiles.PBound}\bigl(F, \mathit{gk}, \operatorname{Stage.guard}\bigl(S, j\bigr), \operatorname{Stage.guard}\bigl(S, i\bigr), p\bigr)\Longrightarrow \bigl(|\operatorname{Profiles.flipsTo}\bigl(\operatorname{Witness.parent}\bigl(S, F, i\bigr), \mathsf{false}, x\bigr)| \le \bigl(\mathit{target}+\operatorname{ite}\bigl(\bigl(\bigl(\mathit{da} = \mathit{db}\bigr) \land \bigl(\mathit{db} \le \mathit{degree}\bigr)\bigr), \bigl(\bigl(\bigl(\bigl(\mathit{degree}-\mathit{db}\bigr)-\mathit{gap}\bigr)\cdot a\bigr)+\bigl(\mathit{gap}\cdot \operatorname{Min.min}\bigl(a, p\bigr)\bigr)\bigr), 0\bigr)\bigr)\bigr)\bigr)\bigr)\bigr)\bigr)\bigr)\bigr)\bigr)\bigr)\bigr)\bigr)\bigr)\bigr)\bigr)
--   $$
--
--   Here $\mathbb B=\{\mathsf{false},\mathsf{true}\}$; $\mathcal P_{\mathrm{fin}}(X)$ denotes the finite subsets of $X$. Named functions and predicates refer to their definitions in the cited source. This result supplies the corresponding minmax capacity M row step in the verified $22$-level sensitivity construction.
-- source:
--   https://chatgpt.com/library?file_id=libfile_431310a5a24c81918d3f7bda6cf4262b&account_id=personal; verified archive SHA-256 15679de91204c2f0619380925cb21f560610f5a2467627ac5de8715f34ff3ddd; MinmaxCapacityRows.lean, lines 187–214.

import Definitions.hex_ac.hex_a2.Def_Sensitivity213981Formal_ConditionalOrdinary
import Definitions.hex_f1.hex_d7.Def_Sensitivity213981Formal_MinmaxB
import Definitions.hex_a8.hex_c5.Def_Sensitivity213981Formal_MinmaxPairM
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_9e.hex_91.Def_Sensitivity213981Formal_Supplement_GradedPositiveBoundary
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem Sensitivity213981Formal.ThreeBoundMinmaxTransfer.minmax_capacity_M_row :
∀ {L I V : Type} [inst : LinearOrder.{0} L] [inst_1 : Fintype.{0} I] [inst_2 : Fintype.{0} V]
  (S : Sensitivity213981Formal.ThreeBoundWitness.Stage L I V) (F : L → (I → Bool) → Bool)
  (hF :
    @Sensitivity213981Formal.ThreeBoundProfiles.Nested L I
      (@PartialOrder.toPreorder.{0} L
        (@SemilatticeInf.toPartialOrder.{0} L
          (@Lattice.toSemilatticeInf.{0} L
            (@DistribLattice.toLattice.{0} L (@instDistribLatticeOfLinearOrder.{0} L inst)))))
      F)
  (i j : L)
  (P :
    @Sensitivity213981Formal.ThreeBoundMinmaxTransfer.PairData L I V
      (@PartialOrder.toPreorder.{0} L
        (@SemilatticeInf.toPartialOrder.{0} L
          (@Lattice.toSemilatticeInf.{0} L
            (@DistribLattice.toLattice.{0} L (@instDistribLatticeOfLinearOrder.{0} L inst)))))
      S F i j)
  (gk : L)
  (hg :
    @LE.le.{0} L
      (@Preorder.toLE.{0} L
        (@PartialOrder.toPreorder.{0} L
          (@SemilatticeInf.toPartialOrder.{0} L
            (@Lattice.toSemilatticeInf.{0} L
              (@DistribLattice.toLattice.{0} L (@instDistribLatticeOfLinearOrder.{0} L inst))))))
      gk (@Sensitivity213981Formal.ThreeBoundWitness.Stage.guard L I V S j))
  (x : Prod.{0, 0} (Prod.{0, 0} V Bool) I → Bool) (v : V) (da db degree target gap a p : Nat)
  (hcount :
    @LE.le.{0} Nat instLENat
      (@Finset.card.{0} V (@Sensitivity213981Formal.ThreeBoundWitness.failed L I V inst_2 S F j x v)) db)
  (hdb : @LE.le.{0} Nat instLENat db (@Sensitivity213981Formal.ThreeBoundWitness.Stage.tolerance L I V S j))
  (hb :
    @Eq.{1} Bool
      (@Sensitivity213981Formal.ThreeBoundMinmaxTransfer.mm L I F
        (@Sensitivity213981Formal.ThreeBoundMinmaxTransfer.PairData.strongLower L I V
          (@PartialOrder.toPreorder.{0} L
            (@SemilatticeInf.toPartialOrder.{0} L
              (@Lattice.toSemilatticeInf.{0} L
                (@DistribLattice.toLattice.{0} L (@instDistribLatticeOfLinearOrder.{0} L inst)))))
          S F i j P db)
        (@Sensitivity213981Formal.ThreeBoundMinmaxTransfer.PairData.strongUpper L I V
          (@PartialOrder.toPreorder.{0} L
            (@SemilatticeInf.toPartialOrder.{0} L
              (@Lattice.toSemilatticeInf.{0} L
                (@DistribLattice.toLattice.{0} L (@instDistribLatticeOfLinearOrder.{0} L inst)))))
          S F i j P db)
        (@Sensitivity213981Formal.ThreeBoundWitness.child I V x v Bool.false)
        (@Sensitivity213981Formal.ThreeBoundWitness.child I V x v Bool.true))
      Bool.true)
  (hda : @LE.le.{0} Nat instLENat da (@Sensitivity213981Formal.ThreeBoundWitness.Stage.tolerance L I V S i))
  (hdba : @LE.le.{0} Nat instLENat db da)
  (ha :
    @Eq.{1} Bool
      (@Sensitivity213981Formal.ThreeBoundMinmaxTransfer.mm L I F
        (@Sensitivity213981Formal.ThreeBoundMinmaxTransfer.PairData.weakLower L I V
          (@PartialOrder.toPreorder.{0} L
            (@SemilatticeInf.toPartialOrder.{0} L
              (@Lattice.toSemilatticeInf.{0} L
                (@DistribLattice.toLattice.{0} L (@instDistribLatticeOfLinearOrder.{0} L inst)))))
          S F i j P da)
        (@Sensitivity213981Formal.ThreeBoundMinmaxTransfer.PairData.weakUpper L I V
          (@PartialOrder.toPreorder.{0} L
            (@SemilatticeInf.toPartialOrder.{0} L
              (@Lattice.toSemilatticeInf.{0} L
                (@DistribLattice.toLattice.{0} L (@instDistribLatticeOfLinearOrder.{0} L inst)))))
          S F i j P da)
        (@Sensitivity213981Formal.ThreeBoundWitness.child I V x v Bool.false)
        (@Sensitivity213981Formal.ThreeBoundWitness.child I V x v Bool.true))
      Bool.true)
  (hdegree :
    @Eq.{1} Nat (@Finset.card.{0} V (@Sensitivity213981Formal.ThreeBoundPositive.outgoing L I V inst_2 S v)) degree)
  (htarget :
    @LE.le.{0} Nat instLENat
      (@Finset.card.{0} (Prod.{0, 0} (Prod.{0, 0} V Bool) I)
        (@Sensitivity213981Formal.ThreeBoundMinmaxTransfer.mmTargetBits L I V inst_1 F
          (@Sensitivity213981Formal.ThreeBoundMinmaxTransfer.PairData.weakLower L I V
            (@PartialOrder.toPreorder.{0} L
              (@SemilatticeInf.toPartialOrder.{0} L
                (@Lattice.toSemilatticeInf.{0} L
                  (@DistribLattice.toLattice.{0} L (@instDistribLatticeOfLinearOrder.{0} L inst)))))
            S F i j P db)
          (@Sensitivity213981Formal.ThreeBoundMinmaxTransfer.PairData.weakUpper L I V
            (@PartialOrder.toPreorder.{0} L
              (@SemilatticeInf.toPartialOrder.{0} L
                (@Lattice.toSemilatticeInf.{0} L
                  (@DistribLattice.toLattice.{0} L (@instDistribLatticeOfLinearOrder.{0} L inst)))))
            S F i j P db)
          x v))
      target)
  (hgap :
    @LE.le.{0} Nat instLENat gap
      (@HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat)
        (@Finset.card.{0} V (@Sensitivity213981Formal.ThreeBoundConditional.guardFailures L I V inst_2 S F gk x v))
        (@Finset.card.{0} V (@Sensitivity213981Formal.ThreeBoundWitness.failed L I V inst_2 S F j x v))))
  (hA :
    @Sensitivity213981Formal.ThreeBoundProfiles.ABound L I inst_1 F
      (@Sensitivity213981Formal.ThreeBoundWitness.Stage.guard L I V S j)
      (@Sensitivity213981Formal.ThreeBoundWitness.Stage.guard L I V S i) a)
  (hP :
    @Sensitivity213981Formal.ThreeBoundProfiles.PBound L I inst_1 F gk
      (@Sensitivity213981Formal.ThreeBoundWitness.Stage.guard L I V S j)
      (@Sensitivity213981Formal.ThreeBoundWitness.Stage.guard L I V S i) p),
  @LE.le.{0} Nat instLENat
    (@Finset.card.{0} (Prod.{0, 0} (Prod.{0, 0} V Bool) I)
      (@Sensitivity213981Formal.ThreeBoundProfiles.flipsTo (Prod.{0, 0} (Prod.{0, 0} V Bool) I)
        (@instFintypeProd.{0, 0} (Prod.{0, 0} V Bool) I (@instFintypeProd.{0, 0} V Bool inst_2 Bool.fintype) inst_1)
        (@Sensitivity213981Formal.ThreeBoundWitness.parent L I V inst_2 S F i) Bool.false x))
    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) target
      (@ite.{1} Nat (And (@Eq.{1} Nat da db) (@LE.le.{0} Nat instLENat db degree))
        (@instDecidableAnd (@Eq.{1} Nat da db) (@LE.le.{0} Nat instLENat db degree) (instDecidableEqNat da db)
          (Nat.decLe db degree))
        (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)
            (@HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat)
              (@HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat) degree db) gap)
            a)
          (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) gap (@Min.min.{0} Nat instMinNat a p)))
        (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) := by sorry
