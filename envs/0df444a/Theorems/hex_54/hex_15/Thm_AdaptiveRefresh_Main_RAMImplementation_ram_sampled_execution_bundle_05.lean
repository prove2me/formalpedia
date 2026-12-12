-- Prove2me | Theorems.hex_54.hex_15.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_05
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T23:29:24.086604+00:00
-- url     : https://prove2.me/theorems/54157f8a-f519-5bdd-8046-c79d0b0fd723
-- title:
--   Sampled input scan and early repair phases
-- statement:
--   The sampled front end sets up the indexed input, the first repair phases preserve their invariants, and the sampler's selected ranks identify the reference edges.

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
import Theorems.hex_d1.hex_c5.Thm_AdaptiveRefresh_Main_RAMImplementation_OnlinePlacement_iterate_of_running
import Theorems.hex_0f.hex_27.Thm_AdaptiveRefresh_Main_RAMImplementation_incidentForestMask_leafOrder
import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate
import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate
import Theorems.hex_5b.hex_ac.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_init_header
import Theorems.hex_4b.hex_10.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_max_degree_scan
import Theorems.hex_c5.hex_a2.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_dispatch
import Theorems.hex_33.hex_2d.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_01
import Theorems.hex_fb.hex_bb.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_02
import Theorems.hex_fe.hex_cc.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_bundle_03
open MeasureTheory Filter Set VehicleRoutingSurvey.Routing
open scoped Classical BigOperators ENNReal Topology

theorem AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_05 : (∀ (K n m T : ℕ) (η : ℝ) (G : AdaptiveRefresh.Main.Graph) (S S' : AdaptiveRefresh.Main.Strategy) (ω : ℕ → ℝ)
    (tail : AdaptiveRefresh.Main.OnlineProgram),
    AdaptiveRefresh.Main.ValidGraph n G →
      List.length G ≤ m →
        (∀ e ∈ G, e.weight = 1) →
          0 < η →
            n < List.length G →
              AdaptiveRefresh.Main.budgetSamplingRate K m η (AdaptiveRefresh.Main.initialMaxDegree n G) ≠ 1 →
                have p := AdaptiveRefresh.Main.budgetSamplingRate K m η (AdaptiveRefresh.Main.initialMaxDegree n G);
                have b := AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases n m;
                have H := List.filter (fun i => Decidable.decide (ω i < p)) (List.range (List.length G));
                ∃
                  k ≤
                    61 + 106 * List.length G +
                      (12 * n + 15 * List.length G + 8 +
                        (6 * ((Max.max 2 m).log2 + 1) + ((Max.max 2 m).log2 + 1) * (5 * (Max.max 2 m).log2 + 10) + 32)),
                  ∃ halves w,
                    have s :=
                      AdaptiveRefresh.Main.interaction (AdaptiveRefresh.Main.RAMImplementation.indexedScanFront K tail)
                        n m 0 T η G Bool.true S ω k;
                    s.machine.pc = 294 ∧
                      s.machine.halted = Bool.false ∧
                        s.done = Bool.false ∧
                          s.work = k ∧
                            s.history = ([], [], List.map ω (List.range (List.length G))) ∧
                              s.G = G ∧
                                s.outputs = [] ∧
                                  s.message = ([], []) ∧
                                    AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv b G H halves w s.machine.nm
                                        s.machine.rm ∧
                                      (∀ j ∈ H, w j = p⁻¹) ∧
                                        AdaptiveRefresh.Main.RAMImplementation.SampledBaseRegs b s.machine.nr ∧
                                          AdaptiveRefresh.Main.readOutput s.machine =
                                              (AdaptiveRefresh.Main.budgetRefreshRun K m n G η T Bool.false S' ω
                                                  (List.length G)).H ∧
                                            s.machine.nr 119 = b.halfEdgeIdxBase + 2 * m + n + 1 ∧
                                              s.machine.nr 119 ≤ s.machine.nr 151 ∧
                                                (∀ (j : ℕ) (hj : j < List.length G),
                                                    s.machine.nm (s.machine.nr 119 + G[j].id) = j + 1 ∧
                                                      s.machine.nr 119 + G[j].id < s.machine.nr 151) ∧
                                                  s.machine.nr 0 = 0 ∧
                                                    s.machine.nr 100 = n ∧
                                                      s.machine.nr 111 = m ∧
                                                        s.machine.nr 112 = List.length G ∧
                                                          s.machine.rr 20 = p⁻¹ ∧
                                                            s.machine.rr 131 = p ∧
                                                              ∀ (j : ℕ), m ≤ j → s.machine.rm j = 0) ∧
  (∀ (G live : AdaptiveRefresh.Main.Graph) (d u table : ℕ) (active : ℕ → Bool) (nm : ℕ → ℕ) (q : ℝ) (ω : ℕ → ℝ)
      (start : ℕ),
      List.length G ≤ 2 ^ d →
        live =
            List.map (fun i => List.getD G i { id := 0, u := 0, v := 0, weight := 0 })
              (List.filter active (List.range (List.length G))) →
          (∀ i < List.length G, nm (table + (2 ^ d + i)) = i) →
            have leaves :=
              AdaptiveRefresh.Main.RAMImplementation.activeTreeLeaves
                (AdaptiveRefresh.Main.RAMImplementation.incidentForestMask G d active u) d 1;
            have ranks := AdaptiveRefresh.Main.RAMImplementation.gapSelect q ω start 0 leaves.length;
            have indices := List.map (fun r => nm (table + leaves[r]?.getD 0)) ranks;
            List.map (fun i => List.getD G i { id := 0, u := 0, v := 0, weight := 0 }) indices =
              List.map
                (fun r => List.getD (AdaptiveRefresh.Main.incident live u) r { id := 0, u := 0, v := 0, weight := 0 })
                ranks) ∧
    (∀ (K n m T : ℕ) (η : ℝ) (G : AdaptiveRefresh.Main.Graph) (S : AdaptiveRefresh.Main.Strategy) (ω : ℕ → ℝ)
        (s : AdaptiveRefresh.Main.InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
        (ref : AdaptiveRefresh.Main.RefreshState n) (u : Fin n) (score : Fin n → ℝ),
        1 ≤ K →
          AdaptiveRefresh.Main.ValidGraph n G →
            List.length G ≤ m →
              (∀ e ∈ G, e.weight = 1) →
                0 < η →
                  n < List.length G →
                    (∀ (i : ℕ), ω i ∈ Set.Ico 0 1) →
                      s.machine.pc = 544 →
                        s.machine.nr 10 = ↑u →
                          AdaptiveRefresh.Main.RAMImplementation.SampledLoopCore K n m T η G
                              {
                                machine :=
                                  have __src := s.machine;
                                  { pc := 532, nr := __src.nr, rr := __src.rr, nm := __src.nm, rm := __src.rm,
                                    halted := __src.halted },
                                G := s.G, message := s.message, history := s.history, outputs := s.outputs,
                                work := s.work, done := s.done }
                              H halves w liveBool ref →
                            AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv n (2 ^ ((Max.max 2 m).log2 + 1))
                                (s.machine.nr 136) score s.machine.nm s.machine.rm →
                              have d := (Max.max 2 m).log2 + 1;
                              have width := 2 ^ d;
                              have drawCtr := ω s.history.2.2.length;
                              have bound1a1 := 1 + (30 * (d + 1) + 9 * d + 52);
                              ∃ k1a1 ≤ bound1a1,
                                (AdaptiveRefresh.Main.RAMImplementation.DrawTick
                                    (AdaptiveRefresh.Main.onlineStep
                                      (AdaptiveRefresh.Main.RAMImplementation.sampledRefreshProgram K) n m 0 T η G
                                      Bool.true S ω)
                                    s k1a1 s.history.2.2.length 582 fun x => True) ∧
                                  ∃ est' t2,
                                    t2 =
                                        (AdaptiveRefresh.Main.onlineStep
                                              (AdaptiveRefresh.Main.RAMImplementation.sampledRefreshProgram K) n m 0 T η
                                              G Bool.true S ω)^[k1a1]
                                          s ∧
                                      t2.machine.pc = 643 ∧
                                        t2.machine.halted = Bool.false ∧
                                          t2.done = Bool.false ∧
                                            t2.work = s.work + k1a1 ∧
                                              t2.history = (s.history.1, s.history.2.1, s.history.2.2 ++ [drawCtr]) ∧
                                                t2.G = s.G ∧
                                                  t2.outputs = s.outputs ∧
                                                    t2.message = s.message ∧
                                                      (∀ (r : ℕ),
                                                          r ≠ 10 →
                                                            r ≠ 21 →
                                                              r ≠ 22 →
                                                                r < 60 ∨ 67 ≤ r ∧ (r < 80 ∨ 89 < r) →
                                                                  r ≠ 150 → t2.machine.nr r = s.machine.nr r) ∧
                                                        t2.machine.nr 10 = ↑u ∧
                                                          t2.machine.nr 150 = ↑u ∧
                                                            (∀ (r : ℕ),
                                                                r < 60 ∨ 66 ≤ r ∧ r ≠ 80 ∧ r ≠ 81 →
                                                                  t2.machine.rr r = s.machine.rr r) ∧
                                                              (∀ addr < s.machine.nr 135,
                                                                  t2.machine.nm addr = s.machine.nm addr ∧
                                                                    t2.machine.rm addr = s.machine.rm addr) ∧
                                                                est' =
                                                                    (AdaptiveRefresh.Main.contract u Bool.true
                                                                        Bool.false drawCtr ref).estimated ∧
                                                                  (∀ (v : Fin n), 0 ≤ est' v) ∧
                                                                    AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv n
                                                                        width (s.machine.nr 135) est' t2.machine.nm
                                                                        t2.machine.rm ∧
                                                                      AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv
                                                                        n width (s.machine.nr 136) score t2.machine.nm
                                                                        t2.machine.rm) ∧
      (∀ (K n m T : ℕ) (η : ℝ) (G : AdaptiveRefresh.Main.Graph) (S : AdaptiveRefresh.Main.Strategy) (ω : ℕ → ℝ)
          (s t2 : AdaptiveRefresh.Main.InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ)
          (liveBool : ℕ → Bool) (ref : AdaptiveRefresh.Main.RefreshState n) (u : Fin n) (score est' : Fin n → ℝ),
          1 ≤ K →
            AdaptiveRefresh.Main.ValidGraph n G →
              List.length G ≤ m →
                (∀ e ∈ G, e.weight = 1) →
                  0 < η →
                    n < List.length G →
                      (∀ (i : ℕ), ω i ∈ Set.Ico 0 1) →
                        AdaptiveRefresh.Main.RAMImplementation.SampledLoopCore K n m T η G
                            {
                              machine :=
                                have __src := s.machine;
                                { pc := 532, nr := __src.nr, rr := __src.rr, nm := __src.nm, rm := __src.rm,
                                  halted := __src.halted },
                              G := s.G, message := s.message, history := s.history, outputs := s.outputs,
                              work := s.work, done := s.done }
                            H halves w liveBool ref →
                          t2.machine.pc = 643 →
                            t2.machine.halted = Bool.false →
                              t2.done = Bool.false →
                                t2.history = (s.history.1, s.history.2.1, s.history.2.2 ++ [ω s.history.2.2.length]) →
                                  t2.G = s.G →
                                    t2.outputs = s.outputs →
                                      t2.message = s.message →
                                        (∀ (r : ℕ),
                                            r ≠ 10 →
                                              r ≠ 21 →
                                                r ≠ 22 →
                                                  r < 60 ∨ 67 ≤ r ∧ (r < 80 ∨ 89 < r) →
                                                    r ≠ 150 → t2.machine.nr r = s.machine.nr r) →
                                          t2.machine.nr 10 = ↑u →
                                            t2.machine.nr 150 = ↑u →
                                              (∀ (r : ℕ),
                                                  r < 60 ∨ 66 ≤ r ∧ r ≠ 80 ∧ r ≠ 81 →
                                                    t2.machine.rr r = s.machine.rr r) →
                                                (∀ addr < s.machine.nr 135,
                                                    t2.machine.nm addr = s.machine.nm addr ∧
                                                      t2.machine.rm addr = s.machine.rm addr) →
                                                  AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv n
                                                      (2 ^ ((Max.max 2 m).log2 + 1)) (s.machine.nr 135) est'
                                                      t2.machine.nm t2.machine.rm →
                                                    AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv n
                                                        (2 ^ ((Max.max 2 m).log2 + 1)) (s.machine.nr 136) score
                                                        t2.machine.nm t2.machine.rm →
                                                      have b :=
                                                        AdaptiveRefresh.Main.RAMImplementation.canonicalSampledBases n
                                                          m;
                                                      have d := (Max.max 2 m).log2 + 1;
                                                      have width := 2 ^ d;
                                                      have stride := 2 * width;
                                                      have table := s.machine.nr 151;
                                                      have leaf := table + n;
                                                      have dense := leaf + stride;
                                                      have links := dense + m;
                                                      have arena := links + stride;
                                                      have treeBase :=
                                                        AdaptiveRefresh.Main.RAMImplementation.vertexTreeBase
                                                          (s.machine.nr 153) d ↑u;
                                                      have posStart := s.machine.nr 137 + (2 * m + 2);
                                                      have gapScratchBase := posStart + (m + 2);
                                                      have p :=
                                                        AdaptiveRefresh.Main.budgetSamplingRate K m η
                                                          (AdaptiveRefresh.Main.initialMaxDegree n G);
                                                      have boundPrep :=
                                                        6 * (halves ↑u).length + (d + 1) * (5 * d + 10) + 25;
                                                      ∃ k2 ≤ boundPrep,
                                                        ∃ t3,
                                                          t3 =
                                                              (AdaptiveRefresh.Main.onlineStep
                                                                    (AdaptiveRefresh.Main.RAMImplementation.sampledRefreshProgram
                                                                      K)
                                                                    n m 0 T η G Bool.true S ω)^[k2]
                                                                t2 ∧
                                                            t3.machine.pc = 681 ∧
                                                              t3.machine.halted = Bool.false ∧
                                                                t3.done = Bool.false ∧
                                                                  t3.work = t2.work + k2 ∧
                                                                    t3.history = t2.history ∧
                                                                      t3.G = s.G ∧
                                                                        t3.outputs = s.outputs ∧
                                                                          t3.message = s.message ∧
                                                                            AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv
                                                                                b G H halves w t3.machine.nm
                                                                                t3.machine.rm ∧
                                                                              AdaptiveRefresh.Main.RAMImplementation.SampledBaseRegs
                                                                                  b t3.machine.nr ∧
                                                                                AdaptiveRefresh.Main.RAMImplementation.ValidActiveTree
                                                                                    t3.machine.rm treeBase
                                                                                    (AdaptiveRefresh.Main.RAMImplementation.incidentForestMask
                                                                                      G d liveBool ↑u)
                                                                                    d 1 ∧
                                                                                  t3.machine.nr 0 = 0 ∧
                                                                                    t3.machine.nr 10 = ↑u ∧
                                                                                      t3.machine.nr 40 =
                                                                                          List.length
                                                                                            (AdaptiveRefresh.Main.incident
                                                                                              ref.live ↑u) ∧
                                                                                        t3.machine.nr 41 =
                                                                                            gapScratchBase ∧
                                                                                          t3.machine.nr 55 = treeBase ∧
                                                                                            t3.machine.nr 56 = d ∧
                                                                                              t3.machine.nr 57 = leaf ∧
                                                                                                t3.machine.nr 58 =
                                                                                                    posStart ∧
                                                                                                  t3.machine.nr 147 =
                                                                                                      s.machine.nr 137 +
                                                                                                        (halves
                                                                                                            ↑u).length ∧
                                                                                                    t3.machine.nr 150 =
                                                                                                        ↑u ∧
                                                                                                      (∀ (r : ℕ),
                                                                                                          100 ≤ r →
                                                                                                            r ≠ 144 →
                                                                                                              r ≠ 145 →
                                                                                                                r ≠
                                                                                                                    146 →
                                                                                                                  r ≠
                                                                                                                      147 →
                                                                                                                    r ≠
                                                                                                                        150 →
                                                                                                                      t3.machine.nr
                                                                                                                          r =
                                                                                                                        s.machine.nr
                                                                                                                          r) ∧
                                                                                                        t3.machine.rr
                                                                                                              20 =
                                                                                                            p⁻¹ ∧
                                                                                                          t3.machine.rr
                                                                                                                131 =
                                                                                                              p ∧
                                                                                                            t3.machine.rr
                                                                                                                  140 =
                                                                                                                8 *
                                                                                                                  AdaptiveRefresh.Main.initialMaxDegree
                                                                                                                    n
                                                                                                                    G ∧
                                                                                                              t3.machine.rr
                                                                                                                    141 =
                                                                                                                  η *
                                                                                                                      AdaptiveRefresh.Main.initialMaxDegree
                                                                                                                        n
                                                                                                                        G /
                                                                                                                    2 ∧
                                                                                                                AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv
                                                                                                                    n
                                                                                                                    width
                                                                                                                    (s.machine.nr
                                                                                                                      135)
                                                                                                                    est'
                                                                                                                    t3.machine.nm
                                                                                                                    t3.machine.rm ∧
                                                                                                                  AdaptiveRefresh.Main.RAMImplementation.MaxHeapInv
                                                                                                                      n
                                                                                                                      width
                                                                                                                      (s.machine.nr
                                                                                                                        136)
                                                                                                                      score
                                                                                                                      t3.machine.nm
                                                                                                                      t3.machine.rm ∧
                                                                                                                    (∀
                                                                                                                        (i :
                                                                                                                          ℕ)
                                                                                                                        (hi :
                                                                                                                          i <
                                                                                                                            (halves
                                                                                                                                ↑u).length),
                                                                                                                        t3.machine.nm
                                                                                                                            (s.machine.nr
                                                                                                                                137 +
                                                                                                                              i) =
                                                                                                                          (halves
                                                                                                                              ↑u)[i]) ∧
                                                                                                                      (∀
                                                                                                                          (addr :
                                                                                                                            ℕ),
                                                                                                                          b.edgeIdBase ≤
                                                                                                                              addr →
                                                                                                                            addr <
                                                                                                                                s.machine.nr
                                                                                                                                  135 →
                                                                                                                              t3.machine.nm
                                                                                                                                  addr =
                                                                                                                                s.machine.nm
                                                                                                                                  addr) ∧
                                                                                                                        ∀
                                                                                                                          (addr :
                                                                                                                            ℕ),
                                                                                                                          m ≤
                                                                                                                              addr →
                                                                                                                            addr <
                                                                                                                                s.machine.nr
                                                                                                                                  135 →
                                                                                                                              t3.machine.rm
                                                                                                                                  addr =
                                                                                                                                s.machine.rm
                                                                                                                                  addr) ∧
        ∀ {b : AdaptiveRefresh.Main.RAMImplementation.SampledBases},
          AdaptiveRefresh.Main.RAMImplementation.DisjointSampledBases b →
            ∀ {G : AdaptiveRefresh.Main.Graph} {H : List ℕ} {halves : ℕ → List ℕ} {w : ℕ → ℝ} {nm nm' : ℕ → ℕ}
              {rm rm' : ℕ → ℝ},
              AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv b G H halves w nm rm →
                (∀ addr < b.halfEdgeIdxBase + (2 * b.m + 1), nm' addr = nm addr) →
                  (∀ addr < b.m, rm' addr = rm addr) →
                    AdaptiveRefresh.Main.RAMImplementation.SampledGraphInv b G H halves w nm' rm' := by sorry
