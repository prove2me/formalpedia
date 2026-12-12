-- Prove2me | Theorems.hex_84.hex_1f.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_06
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T23:49:22.638358+00:00
-- url     : https://prove2.me/theorems/841f2778-0240-5bcf-aa93-d4b7b08901f3
-- title:
--   Incident removal and post-refresh state
-- statement:
--   Removing incident sampled edges preserves packed storage. The post-refresh phase restores the loop state, and the relevant repair blocks have the stated offsets.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
import Theorems.hex_36.hex_f1.Thm_AdaptiveRefresh_Main_RAMImplementation_degree_after_refresh_eq_of_not_adj
import Theorems.hex_50.hex_75.Thm_AdaptiveRefresh_Main_RAMImplementation_delCopyCode_correct
import Theorems.hex_a5.hex_94.Thm_AdaptiveRefresh_Main_RAMImplementation_delDegLinkCode_correct
import Theorems.hex_88.hex_01.Thm_AdaptiveRefresh_Main_RAMImplementation_delMetaLoadCode_correct
import Theorems.hex_d5.hex_7f.Thm_AdaptiveRefresh_Main_RAMImplementation_halfUnlinkKernel_correct
import Theorems.hex_fb.hex_12.Thm_AdaptiveRefresh_Main_RAMImplementation_halves_after_refresh_length
import Theorems.hex_0f.hex_27.Thm_AdaptiveRefresh_Main_RAMImplementation_incidentForestMask_leafOrder
import Theorems.hex_5c.hex_86.Thm_AdaptiveRefresh_Main_RAMImplementation_packed_sampled_degree
import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate
import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate
import Theorems.hex_fb.hex_bb.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_02
import Theorems.hex_54.hex_15.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_05
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_06 : (∀ (n d : ℕ) (G live : AdaptiveRefresh.Main.Graph) (liveBool : ℕ → Bool) (rm : ℕ → ℝ) (base : ℕ),
    AdaptiveRefresh.Main.ValidGraph n G →
      (∀ e ∈ G, e.weight = 1) →
        List.length G ≤ 2 ^ d →
          live =
              List.map (fun j => List.getD G j { id := 0, u := 0, v := 0, weight := 0 })
                (List.filter liveBool (List.range (List.length G))) →
            List.Sublist live G →
              ∀ (u : Fin n),
                AdaptiveRefresh.Main.RAMImplementation.ValidActiveTree rm base
                    (AdaptiveRefresh.Main.RAMImplementation.incidentForestMask G d liveBool ↑u) d 1 →
                  rm (base + 1) = AdaptiveRefresh.Main.degree n live u) ∧
  (∀ (tail : AdaptiveRefresh.Main.OnlineProgram),
      (AdaptiveRefresh.Main.RAMImplementation.vertexRefreshProgram tail)[249]? =
        Option.some
          (AdaptiveRefresh.Main.OnlineInstruction.core (VehicleRoutingSurvey.Routing.ArithmeticInstruction.jump 32))) ∧
    (∀ (b : AdaptiveRefresh.Main.RAMImplementation.SampledBases),
        AdaptiveRefresh.Main.RAMImplementation.DisjointSampledBases b →
          ∀ (G : AdaptiveRefresh.Main.Graph) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ)
            (s : VehicleRoutingSurvey.Routing.ArithmeticState),
            ∀ v < b.n,
              AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv b G H halves w s.nm s.rm →
                AdaptiveRefresh.Main.RAMImplementation.SampledBaseRegs b s.nr →
                  s.pc = 0 →
                    s.halted = Bool.false →
                      s.nr 0 = 0 →
                        s.nr 10 = v →
                          ∃ steps ≤ 5 + 93 * (halves v).length,
                            have s' :=
                              (VehicleRoutingSurvey.Routing.arithmeticStep
                                    AdaptiveRefresh.Main.RAMImplementation.removeIncidentKernel)^[steps]
                                s;
                            ∃ H' halves',
                              s'.halted = Bool.true ∧
                                AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv b G H' halves' w s'.nm s'.rm ∧
                                  halves' v = [] ∧
                                    H'.Perm
                                        (List.filter
                                          (fun idx =>
                                            have e := List.getD G idx { id := 0, u := 0, v := 0, weight := 0 };
                                            Decidable.decide (e.u ≠ v ∧ e.v ≠ v))
                                          H) ∧
                                      (∀ r < 10, s'.nr r = s.nr r) ∧
                                        s'.nr 10 = v ∧
                                          (∀ (r : ℕ), 40 ≤ r → r < 90 → s'.nr r = s.nr r) ∧
                                            (∀ (r : ℕ), 100 ≤ r → s'.nr r = s.nr r) ∧
                                              (∀ r < 21, s'.rr r = s.rr r) ∧
                                                (∀ (r : ℕ), 22 ≤ r → s'.rr r = s.rr r) ∧
                                                  (∀ (addr : ℕ), b.edgeIdBase ≤ addr → s'.nm addr = s.nm addr) ∧
                                                    ∀ (addr : ℕ), b.m ≤ addr → s'.rm addr = s.rm addr) ∧
      (∀ (K : ℕ), List.length (AdaptiveRefresh.Main.RAMImplementation.repairBefore684 K) = 684) ∧
        List.length AdaptiveRefresh.Main.RAMImplementation.repairSubroutine = 726 ∧
          (∀ (K n m T : ℕ) (η : ℝ) (G : AdaptiveRefresh.Main.Graph) (S : AdaptiveRefresh.Main.Strategy) (ω : ℕ → ℝ)
              (s t6 : AdaptiveRefresh.Main.InteractionState) (H H_rem selectedEdges : List ℕ)
              (halves halves' : ℕ → List ℕ) (w w' : ℕ → ℝ) (liveBool : ℕ → Bool)
              (ref : AdaptiveRefresh.Main.RefreshState n) (u : Fin n) (score est' : Fin n → ℝ),
              1 ≤ K →
                AdaptiveRefresh.Main.ValidGraph n G →
                  List.length G ≤ m →
                    (∀ e ∈ G, e.weight = 1) →
                      0 < η →
                        n < List.length G →
                          AdaptiveRefresh.Main.RAMImplementation.SampledLoopCore K n m T η G
                              {
                                machine :=
                                  have __src := s.machine;
                                  { pc := 532, nr := __src.nr, rr := __src.rr, nm := __src.nm, rm := __src.rm,
                                    halted := __src.halted },
                                G := s.G, message := s.message, history := s.history, outputs := s.outputs,
                                work := s.work, done := s.done }
                              H halves w liveBool ref →
                            (∀ (v : Fin n),
                                v ≠ u →
                                  (∀ x ∈ halves ↑u,
                                      have idx :=
                                        s.machine.nm
                                          ((AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases n
                                                m).halfEdgeIdxBase +
                                            x);
                                      (List.getD G idx { id := 0, u := 0, v := 0, weight := 0 }).u ≠ ↑v ∧
                                        (List.getD G idx { id := 0, u := 0, v := 0, weight := 0 }).v ≠ ↑v) →
                                    score v =
                                      if
                                          η * AdaptiveRefresh.Main.initialMaxDegree n G / 2 <
                                            |AdaptiveRefresh.Main.degree n ref.H v -
                                                AdaptiveRefresh.Main.degree n ref.live v| then
                                        1
                                      else 0) →
                              t6.machine.pc = 935 →
                                t6.machine.halted = Bool.false →
                                  t6.done = Bool.false →
                                    t6.G = s.G →
                                      t6.machine.nr 0 = 0 →
                                        t6.machine.nr 10 = ↑u →
                                          t6.machine.nr 147 = s.machine.nr 137 + (halves ↑u).length →
                                            (∀ (r : ℕ),
                                                100 ≤ r →
                                                  r ≠ 144 →
                                                    r ≠ 145 →
                                                      r ≠ 146 → r ≠ 147 → r ≠ 150 → t6.machine.nr r = s.machine.nr r) →
                                              t6.machine.rr 20 =
                                                  (AdaptiveRefresh.Main.budgetSamplingRate K m η
                                                      (AdaptiveRefresh.Main.initialMaxDegree n G))⁻¹ →
                                                t6.machine.rr 131 =
                                                    AdaptiveRefresh.Main.budgetSamplingRate K m η
                                                      (AdaptiveRefresh.Main.initialMaxDegree n G) →
                                                  t6.machine.rr 140 = 8 * AdaptiveRefresh.Main.initialMaxDegree n G →
                                                    t6.machine.rr 141 =
                                                        η * AdaptiveRefresh.Main.initialMaxDegree n G / 2 →
                                                      AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv
                                                          (AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases
                                                            n m)
                                                          G (H_rem ++ selectedEdges) halves' w' t6.machine.nm
                                                          t6.machine.rm →
                                                        H_rem.Perm
                                                            (List.filter
                                                              (fun idx =>
                                                                have e :=
                                                                  List.getD G idx
                                                                    { id := 0, u := 0, v := 0, weight := 0 };
                                                                Decidable.decide (e.u ≠ ↑u ∧ e.v ≠ ↑u))
                                                              H) →
                                                          (∀ j ∈ selectedEdges,
                                                              w' j =
                                                                (AdaptiveRefresh.Main.budgetSamplingRate K m η
                                                                    (AdaptiveRefresh.Main.initialMaxDegree n G))⁻¹) →
                                                            (∀ j ∉ selectedEdges, w' j = w j) →
                                                              selectedEdges.length =
                                                                  (AdaptiveRefresh.Main.RAMImplementation.gapSelect
                                                                      (1 -
                                                                        AdaptiveRefresh.Main.budgetSamplingRate K m η
                                                                          (AdaptiveRefresh.Main.initialMaxDegree n G))
                                                                      ω (s.history.2.2.length + 1) 0
                                                                      (List.length
                                                                        (AdaptiveRefresh.Main.incident ref.live
                                                                          ↑u))).length →
                                                                (∀ idx ∈ selectedEdges,
                                                                    idx < List.length G ∧
                                                                      liveBool idx = Bool.true ∧
                                                                        have e :=
                                                                          List.getD G idx
                                                                            { id := 0, u := 0, v := 0, weight := 0 };
                                                                        e.u = ↑u ∨ e.v = ↑u) →
                                                                  est' =
                                                                      (AdaptiveRefresh.Main.contract u Bool.true
                                                                          Bool.false (ω s.history.2.2.length)
                                                                          ref).estimated →
                                                                    (∀ (v : Fin n), 0 ≤ est' v) →
                                                                      AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv
                                                                          n (2 ^ ((Max.max 2 m).log2 + 1))
                                                                          (s.machine.nr 135) est' t6.machine.nm
                                                                          t6.machine.rm →
                                                                        AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv
                                                                            n (2 ^ ((Max.max 2 m).log2 + 1))
                                                                            (s.machine.nr 136) score t6.machine.nm
                                                                            t6.machine.rm →
                                                                          (∀ (i : ℕ) (hi : i < (halves ↑u).length),
                                                                              t6.machine.nm (s.machine.nr 137 + i) =
                                                                                (halves ↑u)[i]) →
                                                                            (∀ (addr : ℕ),
                                                                                (AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases
                                                                                        n m).edgeIdBase ≤
                                                                                    addr →
                                                                                  addr < s.machine.nr 135 →
                                                                                    t6.machine.nm addr =
                                                                                      s.machine.nm addr) →
                                                                              (∀ (addr : ℕ),
                                                                                  m ≤ addr →
                                                                                    addr < s.machine.nr 135 →
                                                                                      t6.machine.rm addr =
                                                                                        s.machine.rm addr) →
                                                                                have d := (Max.max 2 m).log2 + 1;
                                                                                have len :=
                                                                                  List.length
                                                                                    (AdaptiveRefresh.Main.incident
                                                                                      ref.live ↑u);
                                                                                have p :=
                                                                                  AdaptiveRefresh.Main.budgetSamplingRate
                                                                                    K m η
                                                                                    (AdaptiveRefresh.Main.initialMaxDegree
                                                                                      n G);
                                                                                have selected :=
                                                                                  AdaptiveRefresh.Main.RAMImplementation.gapSelect
                                                                                    (1 - p) ω (s.history.2.2.length + 1)
                                                                                    0 len;
                                                                                have stepDeg :=
                                                                                  (d + 1) * (5 * d + 10) +
                                                                                      15 * (d + 1) +
                                                                                    32;
                                                                                have bound34 :=
                                                                                  stepDeg +
                                                                                        (2 * stepDeg + 10) *
                                                                                          ((halves ↑u).length +
                                                                                            selected.length) +
                                                                                      6 +
                                                                                    1;
                                                                                ∃ k34 ≤ bound34,
                                                                                  have t :=
                                                                                    (AdaptiveRefresh.Main.onlineStep
                                                                                          (AdaptiveRefresh.Main.RAMImplementation.sampledRefreshProgram
                                                                                            K)
                                                                                          n m 0 T η G Bool.true S
                                                                                          ω)^[k34]
                                                                                      t6;
                                                                                  have ref' :=
                                                                                    { live := ref.live,
                                                                                      transient := ref.transient,
                                                                                      H :=
                                                                                        AdaptiveRefresh.Main.readOutput
                                                                                          t.machine,
                                                                                      pending := ref.pending,
                                                                                      estimated := est',
                                                                                      trueCounter := ref.trueCounter,
                                                                                      variance := ref.variance,
                                                                                      refreshes := ref.refreshes,
                                                                                      counterRepairs :=
                                                                                        ref.counterRepairs,
                                                                                      deletions := ref.deletions,
                                                                                      stopped := ref.stopped,
                                                                                      history := ref.history };
                                                                                  AdaptiveRefresh.Main.RAMImplementation.SampledLoopInv
                                                                                      K n m T η G t
                                                                                      (H_rem ++ selectedEdges) halves'
                                                                                      w' liveBool ref' ∧
                                                                                    t.work = t6.work + k34 ∧
                                                                                      t.history = t6.history ∧
                                                                                        t.outputs = t6.outputs ∧
                                                                                          t.message = t6.message) ∧
            ∀ (K : ℕ),
              (AdaptiveRefresh.Main.RAMImplementation.sampledRefreshProgram K)[934]? =
                Option.some
                  (AdaptiveRefresh.Main.OnlineInstruction.core
                    (VehicleRoutingSurvey.Routing.ArithmeticInstruction.natAdd 10 150 0)) := by sorry
